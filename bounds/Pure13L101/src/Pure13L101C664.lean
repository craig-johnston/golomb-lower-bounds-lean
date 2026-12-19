import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step119543 : Forces 13 101 11 [1,6,0,0,4,0,8,0,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step190281 : Forces 13 101 12 [1,6,10,0,4,0,8,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step190282 : Forces 13 101 12 [1,6,10,11,4,0,8,0,9,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step277973 : Forces 13 101 13 [1,6,10,0,4,11,8,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step277974 : Forces 13 101 13 [1,6,10,12,4,11,8,0,9,0,2,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step362479 : Forces 13 101 14 [1,6,10,0,4,11,8,12,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step362480 : Forces 13 101 14 [1,6,10,13,4,11,8,12,9,0,2,3] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step362481 : Forces 13 101 14 [1,6,10,0,4,11,8,12,9,13,2,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step277975 : Forces 13 101 13 [1,6,10,0,4,11,8,12,9,0,2,3] [] Required := by
  refine splitGap ?_ step362479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277976 : Forces 13 101 13 [1,6,10,0,4,11,8,0,9,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step190283 : Forces 13 101 12 [1,6,10,0,4,11,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step277973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step277974⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277975⟩, True.intro⟩, step277976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277977 : Forces 13 101 13 [1,6,10,0,4,0,8,11,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step277978 : Forces 13 101 13 [1,6,10,12,4,0,8,11,9,0,2,3] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step277979 : Forces 13 101 13 [1,6,10,0,4,12,8,11,9,0,2,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step277980 : Forces 13 101 13 [1,6,10,0,4,0,8,11,9,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step190284 : Forces 13 101 12 [1,6,10,0,4,0,8,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step277977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step277978⟩, True.intro⟩, step277979⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190285 : Forces 13 101 12 [1,6,10,0,4,0,8,0,9,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step119544 : Forces 13 101 11 [1,6,10,0,4,0,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step190281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190282⟩, True.intro⟩, step190283⟩, True.intro⟩, step190284⟩, True.intro⟩, step190285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190286 : Forces 13 101 12 [1,6,0,10,4,0,8,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step190287 : Forces 13 101 12 [1,6,11,10,4,0,8,0,9,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step277981 : Forces 13 101 13 [1,6,0,10,4,11,8,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step277982 : Forces 13 101 13 [1,6,12,10,4,11,8,0,9,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step362482 : Forces 13 101 14 [1,6,0,10,4,11,8,12,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step362483 : Forces 13 101 14 [1,6,13,10,4,11,8,12,9,0,2,3] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step362484 : Forces 13 101 14 [1,6,0,10,4,11,8,12,9,13,2,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step277983 : Forces 13 101 13 [1,6,0,10,4,11,8,12,9,0,2,3] [] Required := by
  refine splitGap ?_ step362482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362483⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277984 : Forces 13 101 13 [1,6,0,10,4,11,8,0,9,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step190288 : Forces 13 101 12 [1,6,0,10,4,11,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step277981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277983⟩, True.intro⟩, step277984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277985 : Forces 13 101 13 [1,6,0,10,4,0,8,11,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step277986 : Forces 13 101 13 [1,6,12,10,4,0,8,11,9,0,2,3] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step277987 : Forces 13 101 13 [1,6,0,10,4,12,8,11,9,0,2,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step277988 : Forces 13 101 13 [1,6,0,10,4,0,8,11,9,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step190289 : Forces 13 101 12 [1,6,0,10,4,0,8,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step277985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277986⟩, True.intro⟩, True.intro⟩, step277987⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277989 : Forces 13 101 13 [1,6,0,10,4,0,8,0,9,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step277990 : Forces 13 101 13 [1,6,12,10,4,0,8,0,9,11,2,3] [] Required := by
  refine collision 2 4 8 11 22 ?_
  decide +kernel

theorem step277991 : Forces 13 101 13 [1,6,0,10,4,12,8,0,9,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step277992 : Forces 13 101 13 [1,6,0,10,4,0,8,12,9,11,2,3] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step190290 : Forces 13 101 12 [1,6,0,10,4,0,8,0,9,11,2,3] [] Required := by
  refine splitGap ?_ step277989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277990⟩, True.intro⟩, True.intro⟩, step277991⟩, True.intro⟩, step277992⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119545 : Forces 13 101 11 [1,6,0,10,4,0,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step190286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190287⟩, True.intro⟩, True.intro⟩, step190288⟩, True.intro⟩, step190289⟩, True.intro⟩, step190290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190291 : Forces 13 101 12 [1,6,0,0,4,10,8,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step190292 : Forces 13 101 12 [1,6,11,0,4,10,8,0,9,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step277993 : Forces 13 101 13 [1,6,0,11,4,10,8,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step277994 : Forces 13 101 13 [1,6,12,11,4,10,8,0,9,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step362485 : Forces 13 101 14 [1,6,0,11,4,10,8,12,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step362486 : Forces 13 101 14 [1,6,13,11,4,10,8,12,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step362487 : Forces 13 101 14 [1,6,0,11,4,10,8,12,9,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step277995 : Forces 13 101 13 [1,6,0,11,4,10,8,12,9,0,2,3] [] Required := by
  refine splitGap ?_ step362485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277996 : Forces 13 101 13 [1,6,0,11,4,10,8,0,9,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step190293 : Forces 13 101 12 [1,6,0,11,4,10,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step277993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277995⟩, True.intro⟩, step277996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277997 : Forces 13 101 13 [1,6,0,0,4,10,8,11,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step277998 : Forces 13 101 13 [1,6,12,0,4,10,8,11,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step362488 : Forces 13 101 14 [1,6,0,12,4,10,8,11,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step362489 : Forces 13 101 14 [1,6,13,12,4,10,8,11,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step362490 : Forces 13 101 14 [1,6,0,12,4,10,8,11,9,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step277999 : Forces 13 101 13 [1,6,0,12,4,10,8,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step362488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362489⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278000 : Forces 13 101 13 [1,6,0,0,4,10,8,11,9,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step190294 : Forces 13 101 12 [1,6,0,0,4,10,8,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step277997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277998⟩, step277999⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190295 : Forces 13 101 12 [1,6,0,0,4,10,8,0,9,11,2,3] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step119546 : Forces 13 101 11 [1,6,0,0,4,10,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step190291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190292⟩, step190293⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190294⟩, True.intro⟩, step190295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190296 : Forces 13 101 12 [1,6,0,0,4,0,8,10,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step190297 : Forces 13 101 12 [1,6,11,0,4,0,8,10,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step278001 : Forces 13 101 13 [1,6,0,11,4,0,8,10,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step278002 : Forces 13 101 13 [1,6,12,11,4,0,8,10,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step278003 : Forces 13 101 13 [1,6,0,11,4,12,8,10,9,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step278004 : Forces 13 101 13 [1,6,0,11,4,0,8,10,9,12,2,3] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step190298 : Forces 13 101 12 [1,6,0,11,4,0,8,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step278001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278002⟩, True.intro⟩, True.intro⟩, step278003⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190299 : Forces 13 101 12 [1,6,0,0,4,11,8,10,9,0,2,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step278005 : Forces 13 101 13 [1,6,0,0,4,0,8,10,9,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step278006 : Forces 13 101 13 [1,6,12,0,4,0,8,10,9,11,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step278007 : Forces 13 101 13 [1,6,0,12,4,0,8,10,9,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step278008 : Forces 13 101 13 [1,6,0,0,4,12,8,10,9,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step190300 : Forces 13 101 12 [1,6,0,0,4,0,8,10,9,11,2,3] [] Required := by
  refine splitGap ?_ step278005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278006⟩, step278007⟩, True.intro⟩, step278008⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119547 : Forces 13 101 11 [1,6,0,0,4,0,8,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step190296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190297⟩, step190298⟩, True.intro⟩, step190299⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190301 : Forces 13 101 12 [1,6,0,0,4,0,8,0,9,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step190302 : Forces 13 101 12 [1,6,11,0,4,0,8,0,9,10,2,3] [] Required := by
  refine priced 10001 [(1429,p 0x990838f18c5162106),(1428,p 0x26420e3463142908),(1429,p 0x42103463142908)] ?_
  decide +kernel

theorem step190303 : Forces 13 101 12 [1,6,0,11,4,0,8,0,9,10,2,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step190304 : Forces 13 101 12 [1,6,0,0,4,11,8,0,9,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step190305 : Forces 13 101 12 [1,6,0,0,4,0,8,11,9,10,2,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step119548 : Forces 13 101 11 [1,6,0,0,4,0,8,0,9,10,2,3] [] Required := by
  refine splitGap ?_ step190301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190302⟩, step190303⟩, True.intro⟩, step190304⟩, True.intro⟩, step190305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64942 : Forces 13 101 10 [1,6,0,0,4,0,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step119543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119544⟩, step119545⟩, True.intro⟩, step119546⟩, True.intro⟩, step119547⟩, True.intro⟩, step119548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119549 : Forces 13 101 11 [1,6,0,0,4,0,8,0,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step119550 : Forces 13 101 11 [1,6,10,0,4,0,8,0,0,9,2,3] [] Required := by
  refine priced 5 [(1,p 0x2e990838f18c5162106),(1,p 0x9a2420e3463142908)] ?_
  decide +kernel

theorem step119551 : Forces 13 101 11 [1,6,0,10,4,0,8,0,0,9,2,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step119552 : Forces 13 101 11 [1,6,0,0,4,10,8,0,0,9,2,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step278009 : Forces 13 101 13 [1,6,0,0,4,0,8,10,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step278010 : Forces 13 101 13 [1,6,12,0,4,0,8,10,0,9,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step362491 : Forces 13 101 14 [1,6,0,12,4,0,8,10,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step435256 : Forces 13 101 16 [1,6,13,12,4,0,8,10,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step435257 : Forces 13 101 16 [1,6,13,12,4,15,8,10,0,9,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step435258 : Forces 13 101 16 [1,6,13,12,4,0,8,10,15,9,2,3] [] Required := by
  refine collision 2 5 8 12 29 ?_
  decide +kernel

theorem step410855 : Forces 13 101 15 [1,6,13,12,4,0,8,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step435256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435257⟩, True.intro⟩, True.intro⟩, step435258⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362492 : Forces 13 101 14 [1,6,13,12,4,0,8,10,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step410855
  decide +kernel

theorem step362493 : Forces 13 101 14 [1,6,0,12,4,13,8,10,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step435259 : Forces 13 101 16 [1,6,0,12,4,0,8,10,13,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step435260 : Forces 13 101 16 [1,6,15,12,4,0,8,10,13,9,2,3] [] Required := by
  refine collision 2 4 8 12 27 ?_
  decide +kernel

theorem step435261 : Forces 13 101 16 [1,6,0,12,4,15,8,10,13,9,2,3] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step410856 : Forces 13 101 15 [1,6,0,12,4,0,8,10,13,9,2,3] [] Required := by
  refine splitGap ?_ step435259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435260⟩, True.intro⟩, True.intro⟩, step435261⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362494 : Forces 13 101 14 [1,6,0,12,4,0,8,10,13,9,2,3] [] Required := by
  refine advance 9 12 ?_ step410856
  decide +kernel

theorem step278011 : Forces 13 101 13 [1,6,0,12,4,0,8,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step362491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362492⟩, True.intro⟩, True.intro⟩, step362493⟩, True.intro⟩, True.intro⟩, step362494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362495 : Forces 13 101 14 [1,6,0,0,4,12,8,10,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step362496 : Forces 13 101 14 [1,6,13,0,4,12,8,10,0,9,2,3] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step362497 : Forces 13 101 14 [1,6,0,13,4,12,8,10,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step362498 : Forces 13 101 14 [1,6,0,0,4,12,8,10,13,9,2,3] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step278012 : Forces 13 101 13 [1,6,0,0,4,12,8,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step362495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362496⟩, step362497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362499 : Forces 13 101 14 [1,6,0,0,4,0,8,10,12,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step435262 : Forces 13 101 16 [1,6,13,0,4,0,8,10,12,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step435263 : Forces 13 101 16 [1,6,13,15,4,0,8,10,12,9,2,3] [] Required := by
  refine collision 0 5 6 10 39 ?_
  decide +kernel

theorem step435264 : Forces 13 101 16 [1,6,13,0,4,15,8,10,12,9,2,3] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step410857 : Forces 13 101 15 [1,6,13,0,4,0,8,10,12,9,2,3] [] Required := by
  refine splitGap ?_ step435262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step435263⟩, True.intro⟩, step435264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362500 : Forces 13 101 14 [1,6,13,0,4,0,8,10,12,9,2,3] [] Required := by
  refine advance 9 12 ?_ step410857
  decide +kernel

theorem step435265 : Forces 13 101 16 [1,6,0,13,4,0,8,10,12,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step435266 : Forces 13 101 16 [1,6,15,13,4,0,8,10,12,9,2,3] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step435267 : Forces 13 101 16 [1,6,0,13,4,15,8,10,12,9,2,3] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step410858 : Forces 13 101 15 [1,6,0,13,4,0,8,10,12,9,2,3] [] Required := by
  refine splitGap ?_ step435265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435266⟩, True.intro⟩, True.intro⟩, step435267⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362501 : Forces 13 101 14 [1,6,0,13,4,0,8,10,12,9,2,3] [] Required := by
  refine advance 9 12 ?_ step410858
  decide +kernel

theorem step362502 : Forces 13 101 14 [1,6,0,0,4,13,8,10,12,9,2,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step278013 : Forces 13 101 13 [1,6,0,0,4,0,8,10,12,9,2,3] [] Required := by
  refine splitGap ?_ step362499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362500⟩, step362501⟩, True.intro⟩, step362502⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190306 : Forces 13 101 12 [1,6,0,0,4,0,8,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step278009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278010⟩, step278011⟩, True.intro⟩, step278012⟩, True.intro⟩, True.intro⟩, step278013⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119553 : Forces 13 101 11 [1,6,0,0,4,0,8,10,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step190306
  decide +kernel

theorem step119554 : Forces 13 101 11 [1,6,0,0,4,0,8,0,10,9,2,3] [] Required := by
  refine priced 10000 [(3333,p 0x4c841c78c628b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step64943 : Forces 13 101 10 [1,6,0,0,4,0,8,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step119549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119550⟩, step119551⟩, True.intro⟩, step119552⟩, True.intro⟩, step119553⟩, step119554⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64944 : Forces 13 101 10 [1,6,0,0,4,0,0,8,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step119555 : Forces 13 101 11 [1,6,9,0,4,0,0,8,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step119556 : Forces 13 101 11 [1,6,9,10,4,0,0,8,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x32c9294134473143188)] ?_
  decide +kernel

theorem step190307 : Forces 13 101 12 [1,6,9,0,4,10,0,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step190308 : Forces 13 101 12 [1,6,9,11,4,10,0,8,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step278014 : Forces 13 101 13 [1,6,9,0,4,10,11,8,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step278015 : Forces 13 101 13 [1,6,9,12,4,10,11,8,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step362503 : Forces 13 101 14 [1,6,9,0,4,10,11,8,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step362504 : Forces 13 101 14 [1,6,9,13,4,10,11,8,12,0,2,3] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step362505 : Forces 13 101 14 [1,6,9,0,4,10,11,8,12,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step278016 : Forces 13 101 13 [1,6,9,0,4,10,11,8,12,0,2,3] [] Required := by
  refine splitGap ?_ step362503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362504⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278017 : Forces 13 101 13 [1,6,9,0,4,10,11,8,0,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step190309 : Forces 13 101 12 [1,6,9,0,4,10,11,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step278014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278016⟩, step278017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278018 : Forces 13 101 13 [1,6,9,0,4,10,0,8,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step278019 : Forces 13 101 13 [1,6,9,12,4,10,0,8,11,0,2,3] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step362506 : Forces 13 101 14 [1,6,9,0,4,10,12,8,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step362507 : Forces 13 101 14 [1,6,9,13,4,10,12,8,11,0,2,3] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step362508 : Forces 13 101 14 [1,6,9,0,4,10,12,8,11,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step278020 : Forces 13 101 13 [1,6,9,0,4,10,12,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step362506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278021 : Forces 13 101 13 [1,6,9,0,4,10,0,8,11,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step190310 : Forces 13 101 12 [1,6,9,0,4,10,0,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step278018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278019⟩, True.intro⟩, True.intro⟩, step278020⟩, True.intro⟩, True.intro⟩, step278021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190311 : Forces 13 101 12 [1,6,9,0,4,10,0,8,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step119557 : Forces 13 101 11 [1,6,9,0,4,10,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step190307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190308⟩, True.intro⟩, True.intro⟩, step190309⟩, True.intro⟩, step190310⟩, step190311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190312 : Forces 13 101 12 [1,6,9,0,4,0,10,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step190313 : Forces 13 101 12 [1,6,9,11,4,0,10,8,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step190314 : Forces 13 101 12 [1,6,9,0,4,11,10,8,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step278022 : Forces 13 101 13 [1,6,9,0,4,0,10,8,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step278023 : Forces 13 101 13 [1,6,9,12,4,0,10,8,11,0,2,3] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step278024 : Forces 13 101 13 [1,6,9,0,4,12,10,8,11,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step362509 : Forces 13 101 14 [1,6,9,0,4,0,10,8,11,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step362510 : Forces 13 101 14 [1,6,9,13,4,0,10,8,11,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step362511 : Forces 13 101 14 [1,6,9,0,4,13,10,8,11,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step278025 : Forces 13 101 13 [1,6,9,0,4,0,10,8,11,12,2,3] [] Required := by
  refine splitGap ?_ step362509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362510⟩, True.intro⟩, step362511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190315 : Forces 13 101 12 [1,6,9,0,4,0,10,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step278022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278023⟩, True.intro⟩, step278024⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190316 : Forces 13 101 12 [1,6,9,0,4,0,10,8,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step119558 : Forces 13 101 11 [1,6,9,0,4,0,10,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step190312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190313⟩, True.intro⟩, step190314⟩, True.intro⟩, True.intro⟩, step190315⟩, step190316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190317 : Forces 13 101 12 [1,6,9,0,4,0,0,8,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step190318 : Forces 13 101 12 [1,6,9,11,4,0,0,8,10,0,2,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step190319 : Forces 13 101 12 [1,6,9,0,4,11,0,8,10,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step278026 : Forces 13 101 13 [1,6,9,0,4,0,11,8,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step278027 : Forces 13 101 13 [1,6,9,12,4,0,11,8,10,0,2,3] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step278028 : Forces 13 101 13 [1,6,9,0,4,12,11,8,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step278029 : Forces 13 101 13 [1,6,9,0,4,0,11,8,10,12,2,3] [] Required := by
  refine priced 2 [(1,p 0x3463142908)] ?_
  decide +kernel

theorem step190320 : Forces 13 101 12 [1,6,9,0,4,0,11,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step278026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278027⟩, True.intro⟩, step278028⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190321 : Forces 13 101 12 [1,6,9,0,4,0,0,8,10,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step119559 : Forces 13 101 11 [1,6,9,0,4,0,0,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step190317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190318⟩, True.intro⟩, step190319⟩, step190320⟩, True.intro⟩, True.intro⟩, step190321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119560 : Forces 13 101 11 [1,6,9,0,4,0,0,8,0,10,2,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step64945 : Forces 13 101 10 [1,6,9,0,4,0,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step119555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119556⟩, True.intro⟩, step119557⟩, step119558⟩, True.intro⟩, step119559⟩, step119560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119561 : Forces 13 101 11 [1,6,0,9,4,0,0,8,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step119562 : Forces 13 101 11 [1,6,10,9,4,0,0,8,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x32c9294134473143188)] ?_
  decide +kernel

theorem step190322 : Forces 13 101 12 [1,6,0,9,4,10,0,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step190323 : Forces 13 101 12 [1,6,11,9,4,10,0,8,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step278030 : Forces 13 101 13 [1,6,0,9,4,10,11,8,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step278031 : Forces 13 101 13 [1,6,12,9,4,10,11,8,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step435268 : Forces 13 101 16 [1,6,0,9,4,10,11,8,12,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step435269 : Forces 13 101 16 [1,6,15,9,4,10,11,8,12,0,2,3] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step435270 : Forces 13 101 16 [1,6,0,9,4,10,11,8,12,15,2,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step410859 : Forces 13 101 15 [1,6,0,9,4,10,11,8,12,0,2,3] [] Required := by
  refine splitGap ?_ step435268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362512 : Forces 13 101 14 [1,6,0,9,4,10,11,8,12,0,2,3] [] Required := by
  refine advance 4 6 ?_ step410859
  decide +kernel

theorem step278032 : Forces 13 101 13 [1,6,0,9,4,10,11,8,12,0,2,3] [] Required := by
  refine advance 3 5 ?_ step362512
  decide +kernel

theorem step278033 : Forces 13 101 13 [1,6,0,9,4,10,11,8,0,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step190324 : Forces 13 101 12 [1,6,0,9,4,10,11,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step278030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278032⟩, step278033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278034 : Forces 13 101 13 [1,6,0,9,4,10,0,8,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step278035 : Forces 13 101 13 [1,6,12,9,4,10,0,8,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step435271 : Forces 13 101 16 [1,6,0,9,4,10,12,8,11,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step435272 : Forces 13 101 16 [1,6,15,9,4,10,12,8,11,0,2,3] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step435273 : Forces 13 101 16 [1,6,0,9,4,10,12,8,11,15,2,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step410860 : Forces 13 101 15 [1,6,0,9,4,10,12,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step435271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435272⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362513 : Forces 13 101 14 [1,6,0,9,4,10,12,8,11,0,2,3] [] Required := by
  refine advance 4 6 ?_ step410860
  decide +kernel

theorem step278036 : Forces 13 101 13 [1,6,0,9,4,10,12,8,11,0,2,3] [] Required := by
  refine advance 3 5 ?_ step362513
  decide +kernel

theorem step278037 : Forces 13 101 13 [1,6,0,9,4,10,0,8,11,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step190325 : Forces 13 101 12 [1,6,0,9,4,10,0,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step278034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278035⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278036⟩, True.intro⟩, True.intro⟩, step278037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190326 : Forces 13 101 12 [1,6,0,9,4,10,0,8,0,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step119563 : Forces 13 101 11 [1,6,0,9,4,10,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step190322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190323⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190324⟩, True.intro⟩, step190325⟩, step190326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190327 : Forces 13 101 12 [1,6,0,9,4,0,10,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step190328 : Forces 13 101 12 [1,6,11,9,4,0,10,8,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step278038 : Forces 13 101 13 [1,6,0,9,4,11,10,8,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step278039 : Forces 13 101 13 [1,6,12,9,4,11,10,8,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step410861 : Forces 13 101 15 [1,6,0,9,4,11,10,8,12,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410862 : Forces 13 101 15 [1,6,14,9,4,11,10,8,12,0,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step410863 : Forces 13 101 15 [1,6,0,9,4,11,10,8,12,14,2,3] [] Required := by
  refine collision 3 7 7 10 34 ?_
  decide +kernel

theorem step362514 : Forces 13 101 14 [1,6,0,9,4,11,10,8,12,0,2,3] [] Required := by
  refine splitGap ?_ step410861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410862⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278040 : Forces 13 101 13 [1,6,0,9,4,11,10,8,12,0,2,3] [] Required := by
  refine advance 3 5 ?_ step362514
  decide +kernel

theorem step278041 : Forces 13 101 13 [1,6,0,9,4,11,10,8,0,12,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step190329 : Forces 13 101 12 [1,6,0,9,4,11,10,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step278038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278040⟩, step278041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278042 : Forces 13 101 13 [1,6,0,9,4,0,10,8,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step278043 : Forces 13 101 13 [1,6,12,9,4,0,10,8,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step410864 : Forces 13 101 15 [1,6,0,9,4,12,10,8,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410865 : Forces 13 101 15 [1,6,14,9,4,12,10,8,11,0,2,3] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step410866 : Forces 13 101 15 [1,6,0,9,4,12,10,8,11,14,2,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step362515 : Forces 13 101 14 [1,6,0,9,4,12,10,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step410864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278044 : Forces 13 101 13 [1,6,0,9,4,12,10,8,11,0,2,3] [] Required := by
  refine advance 3 5 ?_ step362515
  decide +kernel

theorem step435274 : Forces 13 101 16 [1,6,0,9,4,0,10,8,11,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step435275 : Forces 13 101 16 [1,6,15,9,4,0,10,8,11,12,2,3] [] Required := by
  refine collision 2 5 8 12 28 ?_
  decide +kernel

theorem step435276 : Forces 13 101 16 [1,6,0,9,4,15,10,8,11,12,2,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step410867 : Forces 13 101 15 [1,6,0,9,4,0,10,8,11,12,2,3] [] Required := by
  refine splitGap ?_ step435274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435275⟩, True.intro⟩, True.intro⟩, step435276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362516 : Forces 13 101 14 [1,6,0,9,4,0,10,8,11,12,2,3] [] Required := by
  refine advance 9 11 ?_ step410867
  decide +kernel

theorem step278045 : Forces 13 101 13 [1,6,0,9,4,0,10,8,11,12,2,3] [] Required := by
  refine advance 3 5 ?_ step362516
  decide +kernel

theorem step190330 : Forces 13 101 12 [1,6,0,9,4,0,10,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step278042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278043⟩, True.intro⟩, True.intro⟩, step278044⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190331 : Forces 13 101 12 [1,6,0,9,4,0,10,8,0,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step119564 : Forces 13 101 11 [1,6,0,9,4,0,10,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step190327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190328⟩, True.intro⟩, True.intro⟩, step190329⟩, True.intro⟩, True.intro⟩, step190330⟩, step190331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190332 : Forces 13 101 12 [1,6,0,9,4,0,0,8,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step190333 : Forces 13 101 12 [1,6,11,9,4,0,0,8,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step278046 : Forces 13 101 13 [1,6,0,9,4,11,0,8,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step278047 : Forces 13 101 13 [1,6,12,9,4,11,0,8,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step410868 : Forces 13 101 15 [1,6,0,9,4,11,12,8,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410869 : Forces 13 101 15 [1,6,14,9,4,11,12,8,10,0,2,3] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step410870 : Forces 13 101 15 [1,6,0,9,4,11,12,8,10,14,2,3] [] Required := by
  refine collision 3 6 8 10 24 ?_
  decide +kernel

theorem step362517 : Forces 13 101 14 [1,6,0,9,4,11,12,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step410868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410869⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278048 : Forces 13 101 13 [1,6,0,9,4,11,12,8,10,0,2,3] [] Required := by
  refine advance 3 5 ?_ step362517
  decide +kernel

theorem step278049 : Forces 13 101 13 [1,6,0,9,4,11,0,8,10,12,2,3] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step190334 : Forces 13 101 12 [1,6,0,9,4,11,0,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step278046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278047⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278048⟩, True.intro⟩, True.intro⟩, step278049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278050 : Forces 13 101 13 [1,6,0,9,4,0,11,8,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step278051 : Forces 13 101 13 [1,6,12,9,4,0,11,8,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step410871 : Forces 13 101 15 [1,6,0,9,4,12,11,8,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410872 : Forces 13 101 15 [1,6,14,9,4,12,11,8,10,0,2,3] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step410873 : Forces 13 101 15 [1,6,0,9,4,12,11,8,10,14,2,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step362518 : Forces 13 101 14 [1,6,0,9,4,12,11,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step410871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278052 : Forces 13 101 13 [1,6,0,9,4,12,11,8,10,0,2,3] [] Required := by
  refine advance 3 5 ?_ step362518
  decide +kernel

theorem step435277 : Forces 13 101 16 [1,6,0,9,4,0,11,8,10,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step435278 : Forces 13 101 16 [1,6,15,9,4,0,11,8,10,12,2,3] [] Required := by
  refine collision 2 4 8 11 24 ?_
  decide +kernel

theorem step435279 : Forces 13 101 16 [1,6,0,9,4,15,11,8,10,12,2,3] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step410874 : Forces 13 101 15 [1,6,0,9,4,0,11,8,10,12,2,3] [] Required := by
  refine splitGap ?_ step435277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435278⟩, True.intro⟩, True.intro⟩, step435279⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362519 : Forces 13 101 14 [1,6,0,9,4,0,11,8,10,12,2,3] [] Required := by
  refine advance 9 11 ?_ step410874
  decide +kernel

theorem step278053 : Forces 13 101 13 [1,6,0,9,4,0,11,8,10,12,2,3] [] Required := by
  refine advance 3 5 ?_ step362519
  decide +kernel

theorem step190335 : Forces 13 101 12 [1,6,0,9,4,0,11,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step278050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278051⟩, True.intro⟩, True.intro⟩, step278052⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190336 : Forces 13 101 12 [1,6,0,9,4,0,0,8,10,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step119565 : Forces 13 101 11 [1,6,0,9,4,0,0,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step190332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190333⟩, True.intro⟩, True.intro⟩, step190334⟩, step190335⟩, True.intro⟩, True.intro⟩, step190336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119566 : Forces 13 101 11 [1,6,0,9,4,0,0,8,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x4a523c631818c6)] ?_
  decide +kernel

theorem step64946 : Forces 13 101 10 [1,6,0,9,4,0,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step119561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119562⟩, True.intro⟩, True.intro⟩, step119563⟩, step119564⟩, True.intro⟩, step119565⟩, step119566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119567 : Forces 13 101 11 [1,6,0,0,4,9,0,8,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step190337 : Forces 13 101 12 [1,6,10,0,4,9,0,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step190338 : Forces 13 101 12 [1,6,10,11,4,9,0,8,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step278054 : Forces 13 101 13 [1,6,10,0,4,9,11,8,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step278055 : Forces 13 101 13 [1,6,10,12,4,9,11,8,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step278056 : Forces 13 101 13 [1,6,10,0,4,9,11,8,12,0,2,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step278057 : Forces 13 101 13 [1,6,10,0,4,9,11,8,0,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step190339 : Forces 13 101 12 [1,6,10,0,4,9,11,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step278054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278056⟩, step278057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278058 : Forces 13 101 13 [1,6,10,0,4,9,0,8,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step278059 : Forces 13 101 13 [1,6,10,12,4,9,0,8,11,0,2,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step410875 : Forces 13 101 15 [1,6,10,0,4,9,12,8,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step410876 : Forces 13 101 15 [1,6,10,14,4,9,12,8,11,0,2,3] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step410877 : Forces 13 101 15 [1,6,10,0,4,9,12,8,11,14,2,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step362520 : Forces 13 101 14 [1,6,10,0,4,9,12,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step410875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278060 : Forces 13 101 13 [1,6,10,0,4,9,12,8,11,0,2,3] [] Required := by
  refine advance 4 6 ?_ step362520
  decide +kernel

theorem step278061 : Forces 13 101 13 [1,6,10,0,4,9,0,8,11,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step190340 : Forces 13 101 12 [1,6,10,0,4,9,0,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step278058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278059⟩, True.intro⟩, True.intro⟩, step278060⟩, True.intro⟩, True.intro⟩, step278061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190341 : Forces 13 101 12 [1,6,10,0,4,9,0,8,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step119568 : Forces 13 101 11 [1,6,10,0,4,9,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step190337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190338⟩, True.intro⟩, True.intro⟩, step190339⟩, True.intro⟩, step190340⟩, step190341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190342 : Forces 13 101 12 [1,6,0,10,4,9,0,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step190343 : Forces 13 101 12 [1,6,11,10,4,9,0,8,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step278062 : Forces 13 101 13 [1,6,0,10,4,9,11,8,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step278063 : Forces 13 101 13 [1,6,12,10,4,9,11,8,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step278064 : Forces 13 101 13 [1,6,0,10,4,9,11,8,12,0,2,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step278065 : Forces 13 101 13 [1,6,0,10,4,9,11,8,0,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step190344 : Forces 13 101 12 [1,6,0,10,4,9,11,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step278062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278063⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278064⟩, step278065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278066 : Forces 13 101 13 [1,6,0,10,4,9,0,8,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step278067 : Forces 13 101 13 [1,6,12,10,4,9,0,8,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step435280 : Forces 13 101 16 [1,6,0,10,4,9,12,8,11,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step435281 : Forces 13 101 16 [1,6,15,10,4,9,12,8,11,0,2,3] [] Required := by
  refine collision 1 4 6 9 31 ?_
  decide +kernel

theorem step435282 : Forces 13 101 16 [1,6,0,10,4,9,12,8,11,15,2,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step410878 : Forces 13 101 15 [1,6,0,10,4,9,12,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step435280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362521 : Forces 13 101 14 [1,6,0,10,4,9,12,8,11,0,2,3] [] Required := by
  refine advance 3 5 ?_ step410878
  decide +kernel

theorem step278068 : Forces 13 101 13 [1,6,0,10,4,9,12,8,11,0,2,3] [] Required := by
  refine advance 4 6 ?_ step362521
  decide +kernel

theorem step278069 : Forces 13 101 13 [1,6,0,10,4,9,0,8,11,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step190345 : Forces 13 101 12 [1,6,0,10,4,9,0,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step278066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278067⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278068⟩, True.intro⟩, True.intro⟩, step278069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190346 : Forces 13 101 12 [1,6,0,10,4,9,0,8,0,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step119569 : Forces 13 101 11 [1,6,0,10,4,9,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step190342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190343⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190344⟩, True.intro⟩, step190345⟩, step190346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190347 : Forces 13 101 12 [1,6,0,0,4,9,10,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step190348 : Forces 13 101 12 [1,6,11,0,4,9,10,8,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step278070 : Forces 13 101 13 [1,6,0,11,4,9,10,8,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step278071 : Forces 13 101 13 [1,6,12,11,4,9,10,8,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step410879 : Forces 13 101 15 [1,6,0,11,4,9,10,8,12,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410880 : Forces 13 101 15 [1,6,14,11,4,9,10,8,12,0,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step410881 : Forces 13 101 15 [1,6,0,11,4,9,10,8,12,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step362522 : Forces 13 101 14 [1,6,0,11,4,9,10,8,12,0,2,3] [] Required := by
  refine splitGap ?_ step410879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278072 : Forces 13 101 13 [1,6,0,11,4,9,10,8,12,0,2,3] [] Required := by
  refine advance 4 6 ?_ step362522
  decide +kernel

theorem step278073 : Forces 13 101 13 [1,6,0,11,4,9,10,8,0,12,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step190349 : Forces 13 101 12 [1,6,0,11,4,9,10,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step278070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278072⟩, step278073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190350 : Forces 13 101 12 [1,6,0,0,4,9,10,8,11,0,2,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step190351 : Forces 13 101 12 [1,6,0,0,4,9,10,8,0,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step119570 : Forces 13 101 11 [1,6,0,0,4,9,10,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step190347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190348⟩, step190349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190350⟩, step190351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190352 : Forces 13 101 12 [1,6,0,0,4,9,0,8,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step190353 : Forces 13 101 12 [1,6,11,0,4,9,0,8,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step278074 : Forces 13 101 13 [1,6,0,11,4,9,0,8,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step278075 : Forces 13 101 13 [1,6,12,11,4,9,0,8,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step410882 : Forces 13 101 15 [1,6,0,11,4,9,12,8,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410883 : Forces 13 101 15 [1,6,14,11,4,9,12,8,10,0,2,3] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step410884 : Forces 13 101 15 [1,6,0,11,4,9,12,8,10,14,2,3] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step362523 : Forces 13 101 14 [1,6,0,11,4,9,12,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step410882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278076 : Forces 13 101 13 [1,6,0,11,4,9,12,8,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step362523
  decide +kernel

theorem step278077 : Forces 13 101 13 [1,6,0,11,4,9,0,8,10,12,2,3] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step190354 : Forces 13 101 12 [1,6,0,11,4,9,0,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step278074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278076⟩, True.intro⟩, True.intro⟩, step278077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278078 : Forces 13 101 13 [1,6,0,0,4,9,11,8,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step278079 : Forces 13 101 13 [1,6,12,0,4,9,11,8,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step410885 : Forces 13 101 15 [1,6,0,12,4,9,11,8,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410886 : Forces 13 101 15 [1,6,14,12,4,9,11,8,10,0,2,3] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step410887 : Forces 13 101 15 [1,6,0,12,4,9,11,8,10,14,2,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step362524 : Forces 13 101 14 [1,6,0,12,4,9,11,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step410885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278080 : Forces 13 101 13 [1,6,0,12,4,9,11,8,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step362524
  decide +kernel

theorem step278081 : Forces 13 101 13 [1,6,0,0,4,9,11,8,10,12,2,3] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step190355 : Forces 13 101 12 [1,6,0,0,4,9,11,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step278078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278079⟩, step278080⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190356 : Forces 13 101 12 [1,6,0,0,4,9,0,8,10,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step119571 : Forces 13 101 11 [1,6,0,0,4,9,0,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step190352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190353⟩, step190354⟩, True.intro⟩, True.intro⟩, step190355⟩, True.intro⟩, True.intro⟩, step190356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119572 : Forces 13 101 11 [1,6,0,0,4,9,0,8,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x4a521ce71218c6)] ?_
  decide +kernel

theorem step64947 : Forces 13 101 10 [1,6,0,0,4,9,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step119567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119568⟩, step119569⟩, True.intro⟩, True.intro⟩, step119570⟩, True.intro⟩, step119571⟩, step119572⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
