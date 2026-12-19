import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step43470 : Forces 13 101 9 [1,0,0,0,0,7,6,0,4,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92838941889e5962882),(1,p 0x64c524992838841879a4922082),(1,p 0x62944c841c69638e1882)] ?_
  decide +kernel

theorem step153728 : Forces 13 101 11 [1,8,0,0,0,7,6,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step235285 : Forces 13 101 12 [1,8,10,0,0,7,6,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step330983 : Forces 13 101 13 [1,8,10,11,0,7,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step330984 : Forces 13 101 13 [1,8,10,11,12,7,6,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step330985 : Forces 13 101 13 [1,8,10,11,0,7,6,12,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step330986 : Forces 13 101 13 [1,8,10,11,0,7,6,0,4,12,3,2] [] Required := by
  refine collision 2 4 8 12 21 ?_
  decide +kernel

theorem step235286 : Forces 13 101 12 [1,8,10,11,0,7,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330984⟩, True.intro⟩, True.intro⟩, step330985⟩, True.intro⟩, step330986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235287 : Forces 13 101 12 [1,8,10,0,11,7,6,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step330987 : Forces 13 101 13 [1,8,10,0,0,7,6,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step428791 : Forces 13 101 15 [1,8,10,12,0,7,6,11,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step428792 : Forces 13 101 15 [1,8,10,12,14,7,6,11,4,0,3,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step428793 : Forces 13 101 15 [1,8,10,12,0,7,6,11,4,14,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step395334 : Forces 13 101 14 [1,8,10,12,0,7,6,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step428791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330988 : Forces 13 101 13 [1,8,10,12,0,7,6,11,4,0,3,2] [] Required := by
  refine advance 5 7 ?_ step395334
  decide +kernel

theorem step330989 : Forces 13 101 13 [1,8,10,0,12,7,6,11,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step330990 : Forces 13 101 13 [1,8,10,0,0,7,6,11,4,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step235288 : Forces 13 101 12 [1,8,10,0,0,7,6,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step330987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330988⟩, step330989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235289 : Forces 13 101 12 [1,8,10,0,0,7,6,0,4,11,3,2] [] Required := by
  refine collision 1 3 8 11 18 ?_
  decide +kernel

theorem step153729 : Forces 13 101 11 [1,8,10,0,0,7,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step235286⟩, step235287⟩, True.intro⟩, True.intro⟩, step235288⟩, True.intro⟩, step235289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235290 : Forces 13 101 12 [1,8,0,10,0,7,6,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step330991 : Forces 13 101 13 [1,8,11,10,0,7,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step330992 : Forces 13 101 13 [1,8,11,10,12,7,6,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step330993 : Forces 13 101 13 [1,8,11,10,0,7,6,12,4,0,3,2] [] Required := by
  refine collision 1 4 5 9 29 ?_
  decide +kernel

theorem step330994 : Forces 13 101 13 [1,8,11,10,0,7,6,0,4,12,3,2] [] Required := by
  refine collision 2 4 8 12 21 ?_
  decide +kernel

theorem step235291 : Forces 13 101 12 [1,8,11,10,0,7,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330992⟩, True.intro⟩, True.intro⟩, step330993⟩, True.intro⟩, step330994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330995 : Forces 13 101 13 [1,8,0,10,11,7,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330996 : Forces 13 101 13 [1,8,12,10,11,7,6,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step330997 : Forces 13 101 13 [1,8,0,10,11,7,6,12,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step330998 : Forces 13 101 13 [1,8,0,10,11,7,6,0,4,12,3,2] [] Required := by
  refine collision 3 5 8 12 21 ?_
  decide +kernel

theorem step235292 : Forces 13 101 12 [1,8,0,10,11,7,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330997⟩, True.intro⟩, step330998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330999 : Forces 13 101 13 [1,8,0,10,0,7,6,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331000 : Forces 13 101 13 [1,8,12,10,0,7,6,11,4,0,3,2] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step428794 : Forces 13 101 15 [1,8,0,10,12,7,6,11,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428795 : Forces 13 101 15 [1,8,14,10,12,7,6,11,4,0,3,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step428796 : Forces 13 101 15 [1,8,0,10,12,7,6,11,4,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step395335 : Forces 13 101 14 [1,8,0,10,12,7,6,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step428794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428795⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331001 : Forces 13 101 13 [1,8,0,10,12,7,6,11,4,0,3,2] [] Required := by
  refine advance 5 7 ?_ step395335
  decide +kernel

theorem step331002 : Forces 13 101 13 [1,8,0,10,0,7,6,11,4,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step235293 : Forces 13 101 12 [1,8,0,10,0,7,6,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step330999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331000⟩, True.intro⟩, step331001⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235294 : Forces 13 101 12 [1,8,0,10,0,7,6,0,4,11,3,2] [] Required := by
  refine priced 10002 [(323,p 0x32520e25061e39482c418820c2),(967,p 0x1325071e314824318818c2),(968,p 0x1321071a294824318818c2)] ?_
  decide +kernel

theorem step153730 : Forces 13 101 11 [1,8,0,10,0,7,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235291⟩, True.intro⟩, step235292⟩, True.intro⟩, True.intro⟩, step235293⟩, True.intro⟩, step235294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235295 : Forces 13 101 12 [1,8,0,0,10,7,6,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step331003 : Forces 13 101 13 [1,8,11,0,10,7,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step331004 : Forces 13 101 13 [1,8,11,12,10,7,6,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step428797 : Forces 13 101 15 [1,8,11,0,10,7,6,12,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step428798 : Forces 13 101 15 [1,8,11,14,10,7,6,12,4,0,3,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step428799 : Forces 13 101 15 [1,8,11,0,10,7,6,12,4,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step395336 : Forces 13 101 14 [1,8,11,0,10,7,6,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step428797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331005 : Forces 13 101 13 [1,8,11,0,10,7,6,12,4,0,3,2] [] Required := by
  refine advance 5 7 ?_ step395336
  decide +kernel

theorem step331006 : Forces 13 101 13 [1,8,11,0,10,7,6,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step235296 : Forces 13 101 12 [1,8,11,0,10,7,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step331003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step331004⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331005⟩, True.intro⟩, step331006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331007 : Forces 13 101 13 [1,8,0,11,10,7,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331008 : Forces 13 101 13 [1,8,12,11,10,7,6,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step428800 : Forces 13 101 15 [1,8,0,11,10,7,6,12,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428801 : Forces 13 101 15 [1,8,14,11,10,7,6,12,4,0,3,2] [] Required := by
  refine collision 1 3 6 9 22 ?_
  decide +kernel

theorem step428802 : Forces 13 101 15 [1,8,0,11,10,7,6,12,4,14,3,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step395337 : Forces 13 101 14 [1,8,0,11,10,7,6,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step428800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331009 : Forces 13 101 13 [1,8,0,11,10,7,6,12,4,0,3,2] [] Required := by
  refine advance 5 7 ?_ step395337
  decide +kernel

theorem step331010 : Forces 13 101 13 [1,8,0,11,10,7,6,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step235297 : Forces 13 101 12 [1,8,0,11,10,7,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step331007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331008⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331009⟩, True.intro⟩, step331010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235298 : Forces 13 101 12 [1,8,0,0,10,7,6,11,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step235299 : Forces 13 101 12 [1,8,0,0,10,7,6,0,4,11,3,2] [] Required := by
  refine priced 8 [(2,p 0x890838b1c318818c2),(2,p 0x1121071618c6)] ?_
  decide +kernel

theorem step153731 : Forces 13 101 11 [1,8,0,0,10,7,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235296⟩, step235297⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235298⟩, True.intro⟩, step235299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235300 : Forces 13 101 12 [1,8,0,0,0,7,6,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step235301 : Forces 13 101 12 [1,8,11,0,0,7,6,10,4,0,3,2] [] Required := by
  refine collision 0 3 6 9 20 ?_
  decide +kernel

theorem step331011 : Forces 13 101 13 [1,8,0,11,0,7,6,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331012 : Forces 13 101 13 [1,8,12,11,0,7,6,10,4,0,3,2] [] Required := by
  refine collision 1 3 6 9 20 ?_
  decide +kernel

theorem step331013 : Forces 13 101 13 [1,8,0,11,12,7,6,10,4,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step331014 : Forces 13 101 13 [1,8,0,11,0,7,6,10,4,12,3,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step235302 : Forces 13 101 12 [1,8,0,11,0,7,6,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step331011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331012⟩, True.intro⟩, step331013⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331015 : Forces 13 101 13 [1,8,0,0,11,7,6,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step331016 : Forces 13 101 13 [1,8,12,0,11,7,6,10,4,0,3,2] [] Required := by
  refine collision 1 3 6 9 20 ?_
  decide +kernel

theorem step331017 : Forces 13 101 13 [1,8,0,12,11,7,6,10,4,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step331018 : Forces 13 101 13 [1,8,0,0,11,7,6,10,4,12,3,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step235303 : Forces 13 101 12 [1,8,0,0,11,7,6,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step331015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331016⟩, step331017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235304 : Forces 13 101 12 [1,8,0,0,0,7,6,10,4,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step153732 : Forces 13 101 11 [1,8,0,0,0,7,6,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step235300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235301⟩, step235302⟩, step235303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153733 : Forces 13 101 11 [1,8,0,0,0,7,6,0,4,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step90477 : Forces 13 101 10 [1,8,0,0,0,7,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153729⟩, step153730⟩, step153731⟩, True.intro⟩, True.intro⟩, step153732⟩, True.intro⟩, step153733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43471 : Forces 13 101 9 [1,8,0,0,0,7,6,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step90477
  decide +kernel

theorem step90478 : Forces 13 101 10 [1,0,8,0,0,7,6,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step235305 : Forces 13 101 12 [1,9,8,0,0,7,6,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step331019 : Forces 13 101 13 [1,9,8,11,0,7,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step331020 : Forces 13 101 13 [1,9,8,11,12,7,6,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step331021 : Forces 13 101 13 [1,9,8,11,0,7,6,12,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step331022 : Forces 13 101 13 [1,9,8,11,0,7,6,0,4,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step235306 : Forces 13 101 12 [1,9,8,11,0,7,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step331019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331020⟩, True.intro⟩, True.intro⟩, step331021⟩, True.intro⟩, step331022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235307 : Forces 13 101 12 [1,9,8,0,11,7,6,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step235308 : Forces 13 101 12 [1,9,8,0,0,7,6,11,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step235309 : Forces 13 101 12 [1,9,8,0,0,7,6,0,4,11,3,2] [] Required := by
  refine collision 0 3 8 11 18 ?_
  decide +kernel

theorem step153734 : Forces 13 101 11 [1,9,8,0,0,7,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step235306⟩, step235307⟩, True.intro⟩, True.intro⟩, step235308⟩, True.intro⟩, step235309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90479 : Forces 13 101 10 [1,9,8,0,0,7,6,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153734
  decide +kernel

theorem step90480 : Forces 13 101 10 [1,0,8,9,0,7,6,0,4,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e394814a3122082),(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step153735 : Forces 13 101 11 [1,0,8,0,9,7,6,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step331023 : Forces 13 101 13 [1,10,8,0,9,7,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step331024 : Forces 13 101 13 [1,10,8,12,9,7,6,0,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step331025 : Forces 13 101 13 [1,10,8,0,9,7,6,12,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step331026 : Forces 13 101 13 [1,10,8,0,9,7,6,0,4,12,3,2] [] Required := by
  refine collision 0 3 8 11 19 ?_
  decide +kernel

theorem step235310 : Forces 13 101 12 [1,10,8,0,9,7,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step331023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step331024⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331025⟩, True.intro⟩, step331026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153736 : Forces 13 101 11 [1,10,8,0,9,7,6,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step235310
  decide +kernel

theorem step153737 : Forces 13 101 11 [1,0,8,10,9,7,6,0,4,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x32629264941c4a0c2105162882),(666,p 0x193149264a0e2106122082)] ?_
  decide +kernel

theorem step153738 : Forces 13 101 11 [1,0,8,0,9,7,6,10,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step153739 : Forces 13 101 11 [1,0,8,0,9,7,6,0,4,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step90481 : Forces 13 101 10 [1,0,8,0,9,7,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153736⟩, True.intro⟩, step153737⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153738⟩, True.intro⟩, step153739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90482 : Forces 13 101 10 [1,0,8,0,0,7,6,9,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step90483 : Forces 13 101 10 [1,0,8,0,0,7,6,0,4,9,3,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step43472 : Forces 13 101 9 [1,0,8,0,0,7,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90479⟩, True.intro⟩, step90480⟩, step90481⟩, True.intro⟩, True.intro⟩, step90482⟩, True.intro⟩, step90483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90484 : Forces 13 101 10 [1,0,0,8,0,7,6,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c4472905962882),(1,p 0x3262924c941c420c3c62904922082),(1,p 0x314a26420e34529038e1882)] ?_
  decide +kernel

theorem step235311 : Forces 13 101 12 [1,9,0,8,0,7,6,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step331027 : Forces 13 101 13 [1,9,11,8,0,7,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step331028 : Forces 13 101 13 [1,9,11,8,12,7,6,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step331029 : Forces 13 101 13 [1,9,11,8,0,7,6,12,4,0,3,2] [] Required := by
  refine collision 0 4 5 9 29 ?_
  decide +kernel

theorem step331030 : Forces 13 101 13 [1,9,11,8,0,7,6,0,4,12,3,2] [] Required := by
  refine collision 0 3 8 12 21 ?_
  decide +kernel

theorem step235312 : Forces 13 101 12 [1,9,11,8,0,7,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step331027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331028⟩, True.intro⟩, True.intro⟩, step331029⟩, True.intro⟩, step331030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331031 : Forces 13 101 13 [1,9,0,8,11,7,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331032 : Forces 13 101 13 [1,9,12,8,11,7,6,0,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step331033 : Forces 13 101 13 [1,9,0,8,11,7,6,12,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step331034 : Forces 13 101 13 [1,9,0,8,11,7,6,0,4,12,3,2] [] Required := by
  refine collision 3 5 8 11 19 ?_
  decide +kernel

theorem step235313 : Forces 13 101 12 [1,9,0,8,11,7,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step331031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331032⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331033⟩, True.intro⟩, step331034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331035 : Forces 13 101 13 [1,9,0,8,0,7,6,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331036 : Forces 13 101 13 [1,9,12,8,0,7,6,11,4,0,3,2] [] Required := by
  refine collision 1 3 6 9 21 ?_
  decide +kernel

theorem step331037 : Forces 13 101 13 [1,9,0,8,12,7,6,11,4,0,3,2] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c520628e3c718838c2),(500,p 0xc98a48c520628e34518828c2)] ?_
  decide +kernel

theorem step331038 : Forces 13 101 13 [1,9,0,8,0,7,6,11,4,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step235314 : Forces 13 101 12 [1,9,0,8,0,7,6,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step331035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331036⟩, True.intro⟩, step331037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235315 : Forces 13 101 12 [1,9,0,8,0,7,6,0,4,11,3,2] [] Required := by
  refine priced 10002 [(323,p 0x32520e25061e39482c418820c2),(967,p 0x1325071e314824318818c2),(968,p 0x1321071a294824318818c2)] ?_
  decide +kernel

theorem step153740 : Forces 13 101 11 [1,9,0,8,0,7,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235312⟩, True.intro⟩, step235313⟩, True.intro⟩, True.intro⟩, step235314⟩, True.intro⟩, step235315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90485 : Forces 13 101 10 [1,9,0,8,0,7,6,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153740
  decide +kernel

theorem step90486 : Forces 13 101 10 [1,0,9,8,0,7,6,0,4,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e394814a3122082),(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step90487 : Forces 13 101 10 [1,0,0,8,9,7,6,0,4,0,3,2] [] Required := by
  refine priced 99 [(1,p 0x19314932620e310612828941079a3082),(10,p 0x64c52499283894185922082),(4,p 0x64c524992838841848e1882)] ?_
  decide +kernel

theorem step90488 : Forces 13 101 10 [1,0,0,8,0,7,6,9,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step90489 : Forces 13 101 10 [1,0,0,8,0,7,6,0,4,9,3,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step43473 : Forces 13 101 9 [1,0,0,8,0,7,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90485⟩, step90486⟩, True.intro⟩, step90487⟩, True.intro⟩, True.intro⟩, step90488⟩, True.intro⟩, step90489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90490 : Forces 13 101 10 [1,0,0,0,8,7,6,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step235316 : Forces 13 101 12 [1,9,0,0,8,7,6,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step235317 : Forces 13 101 12 [1,9,11,0,8,7,6,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step331039 : Forces 13 101 13 [1,9,0,11,8,7,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331040 : Forces 13 101 13 [1,9,12,11,8,7,6,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step331041 : Forces 13 101 13 [1,9,0,11,8,7,6,12,4,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520528e34518828c2),(625,p 0x64c524629034518828c2),(313,p 0x64c52462902c418820c2)] ?_
  decide +kernel

theorem step331042 : Forces 13 101 13 [1,9,0,11,8,7,6,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step235318 : Forces 13 101 12 [1,9,0,11,8,7,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step331039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331041⟩, True.intro⟩, step331042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235319 : Forces 13 101 12 [1,9,0,0,8,7,6,11,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step235320 : Forces 13 101 12 [1,9,0,0,8,7,6,0,4,11,3,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step153741 : Forces 13 101 11 [1,9,0,0,8,7,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235317⟩, step235318⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235319⟩, True.intro⟩, step235320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90491 : Forces 13 101 10 [1,9,0,0,8,7,6,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153741
  decide +kernel

theorem step153742 : Forces 13 101 11 [1,0,9,0,8,7,6,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step331043 : Forces 13 101 13 [1,10,9,0,8,7,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step331044 : Forces 13 101 13 [1,10,9,12,8,7,6,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step428803 : Forces 13 101 15 [1,10,9,0,8,7,6,12,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step428804 : Forces 13 101 15 [1,10,9,14,8,7,6,12,4,0,3,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step428805 : Forces 13 101 15 [1,10,9,0,8,7,6,12,4,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step395338 : Forces 13 101 14 [1,10,9,0,8,7,6,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step428803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428804⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331045 : Forces 13 101 13 [1,10,9,0,8,7,6,12,4,0,3,2] [] Required := by
  refine advance 5 7 ?_ step395338
  decide +kernel

theorem step331046 : Forces 13 101 13 [1,10,9,0,8,7,6,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step235321 : Forces 13 101 12 [1,10,9,0,8,7,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step331043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step331044⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331045⟩, True.intro⟩, step331046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153743 : Forces 13 101 11 [1,10,9,0,8,7,6,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step235321
  decide +kernel

theorem step153744 : Forces 13 101 11 [1,0,9,10,8,7,6,0,4,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x32629264941c4a0c2105162882),(666,p 0x193149264a0e2106122082)] ?_
  decide +kernel

theorem step153745 : Forces 13 101 11 [1,0,9,0,8,7,6,10,4,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x326292314814a38f1883162882),(527,p 0x19314918a40d1883122082)] ?_
  decide +kernel

theorem step153746 : Forces 13 101 11 [1,0,9,0,8,7,6,0,4,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step90492 : Forces 13 101 10 [1,0,9,0,8,7,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153743⟩, True.intro⟩, step153744⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153745⟩, True.intro⟩, step153746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153747 : Forces 13 101 11 [1,0,0,9,8,7,6,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a49925071283084145962882),(1,p 0x64c52499283884184922082),(1,p 0x62944c841c38e1882)] ?_
  decide +kernel

theorem step331047 : Forces 13 101 13 [1,10,0,9,8,7,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331048 : Forces 13 101 13 [1,10,12,9,8,7,6,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step331049 : Forces 13 101 13 [1,10,0,9,8,7,6,12,4,0,3,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e34518828c2)] ?_
  decide +kernel

theorem step331050 : Forces 13 101 13 [1,10,0,9,8,7,6,0,4,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step235322 : Forces 13 101 12 [1,10,0,9,8,7,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step331047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331048⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331049⟩, True.intro⟩, step331050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153748 : Forces 13 101 11 [1,10,0,9,8,7,6,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step235322
  decide +kernel

theorem step153749 : Forces 13 101 11 [1,0,10,9,8,7,6,0,4,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x32629264941c4a0c2105162882),(666,p 0x193149264a0e2106122082)] ?_
  decide +kernel

theorem step153750 : Forces 13 101 11 [1,0,0,9,8,7,6,10,4,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c5205962882),(1,p 0x64c5244922082),(1,p 0xc52838e1882)] ?_
  decide +kernel

theorem step153751 : Forces 13 101 11 [1,0,0,9,8,7,6,0,4,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step90493 : Forces 13 101 10 [1,0,0,9,8,7,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153748⟩, step153749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153750⟩, True.intro⟩, step153751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90494 : Forces 13 101 10 [1,0,0,0,8,7,6,9,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step90495 : Forces 13 101 10 [1,0,0,0,8,7,6,0,4,9,3,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step43474 : Forces 13 101 9 [1,0,0,0,8,7,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90491⟩, step90492⟩, step90493⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90494⟩, True.intro⟩, step90495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43475 : Forces 13 101 9 [1,0,0,0,0,7,6,8,4,0,3,2] [] Required := by
  refine priced 10003 [(143,p 0x326292314818a38c5189a679a3082),(1000,p 0xc98a48a52089a4922082),(143,p 0x64c52479a4922082),(857,p 0x59238a1082)] ?_
  decide +kernel

theorem step43476 : Forces 13 101 9 [1,0,0,0,0,7,6,0,4,8,3,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step19396 : Forces 13 101 8 [1,0,0,0,0,7,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step43470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43471⟩, step43472⟩, step43473⟩, step43474⟩, True.intro⟩, True.intro⟩, step43475⟩, True.intro⟩, step43476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19397 : Forces 13 101 8 [1,0,0,0,0,0,6,7,4,0,3,2] [] Required := by
  refine priced 9998 [(833,p 0x64c524629031472699e5962882),(834,p 0x1a59238a1082),(833,p 0x18c61238a1082)] ?_
  decide +kernel

theorem step19398 : Forces 13 101 8 [1,0,0,0,0,0,6,0,4,7,3,2] [] Required := by
  refine priced 10002 [(455,p 0x1525072279e5922082),(454,p 0x1525072279a58e1882),(455,p 0x1325071e69648e1882),(909,p 0x1321071e69638e1882)] ?_
  decide +kernel

theorem step19399 : Forces 13 101 8 [1,0,0,0,0,0,0,6,4,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a689e5962882),(1,p 0x64c5249a279a4922082),(1,p 0xc52889e69638e1882)] ?_
  decide +kernel

theorem step19400 : Forces 13 101 8 [1,7,0,0,0,0,0,6,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904d33cd2c418820c2),(2,p 0x79a59218c6),(1,p 0x294a)] ?_
  decide +kernel

theorem step43477 : Forces 13 101 9 [1,0,7,0,0,0,0,6,4,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f1483162882),(1,p 0x3262924d13cd1083122082),(1,p 0x18a5113cd14840e1882)] ?_
  decide +kernel

theorem step43478 : Forces 13 101 9 [1,8,7,0,0,0,0,6,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482699e68a41842082102),(2,p 0x1e6962108),(1,p 0x294a)] ?_
  decide +kernel

theorem step43479 : Forces 13 101 9 [1,0,7,8,0,0,0,6,4,0,3,2] [] Required := by
  refine priced 9998 [(341,p 0x32629231482a9a2394818a3162882),(227,p 0x32629231482699e314814a3162882),(568,p 0x3262922d482699e314814a3122082),(1023,p 0x3cd14a50a1082)] ?_
  decide +kernel

theorem step43480 : Forces 13 101 9 [1,0,7,0,8,0,0,6,4,0,3,2] [] Required := by
  refine priced 10004 [(244,p 0x32629231482e992628f1883162882),(244,p 0x32629231482e992628d1883162882),(244,p 0x32629231482a992628d1883162882),(244,p 0x326292314826990628d1883162882),(244,p 0x18c60a1082),(853,p 0xa1082)] ?_
  decide +kernel

theorem step43481 : Forces 13 101 9 [1,0,7,0,0,8,0,6,4,0,3,2] [] Required := by
  refine priced 10000 [(278,p 0x32629231482649cc44d1883162882),(833,p 0x32629231482649cc44d1483122082),(1111,p 0xe738b10840a1082),(278,p 0xb10840a1082)] ?_
  decide +kernel

theorem step43482 : Forces 13 101 9 [1,0,7,0,0,0,8,6,4,0,3,2] [] Required := by
  refine priced 10004 [(695,p 0x326292314818a3934cf1883162882),(33,p 0x326292314818a39344f1483162882),(34,p 0x326292314816a39344d1483122082),(894,p 0x14a50f2c910830e1882),(198,p 0x14a50a1082)] ?_
  decide +kernel

theorem step43483 : Forces 13 101 9 [1,0,7,0,0,0,0,6,4,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x4d344f1483162882),(1,p 0x4d13cd1083122082),(1,p 0x113cd14840e1882)] ?_
  decide +kernel

theorem step19401 : Forces 13 101 8 [1,0,7,0,0,0,0,6,4,0,3,2] [] Required := by
  refine splitGap ?_ step43477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43478⟩, True.intro⟩, step43479⟩, step43480⟩, step43481⟩, step43482⟩, True.intro⟩, True.intro⟩, step43483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19402 : Forces 13 101 8 [1,0,0,7,0,0,0,6,4,0,3,2] [] Required := by
  refine priced 10004 [(455,p 0x64c52462905534472906962882),(606,p 0x64c52462904d33c62905922082),(1212,p 0xf34529438a1082),(151,p 0x14a50a1082)] ?_
  decide +kernel

theorem step43484 : Forces 13 101 9 [1,0,0,0,7,0,0,6,4,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d320c51e5962882),(1,p 0x3262924d11cc51a4922082),(1,p 0x629444f18c51638e1882)] ?_
  decide +kernel

theorem step235323 : Forces 13 101 12 [1,8,0,0,7,0,0,6,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step331051 : Forces 13 101 13 [1,8,11,0,7,0,0,6,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step331052 : Forces 13 101 13 [1,8,11,12,7,0,0,6,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step331053 : Forces 13 101 13 [1,8,11,0,7,12,0,6,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step331054 : Forces 13 101 13 [1,8,11,0,7,0,12,6,4,0,3,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c931478c41852082902)] ?_
  decide +kernel

theorem step331055 : Forces 13 101 13 [1,8,11,0,7,0,0,6,4,12,3,2] [] Required := by
  refine collision 1 3 8 11 19 ?_
  decide +kernel

theorem step235324 : Forces 13 101 12 [1,8,11,0,7,0,0,6,4,0,3,2] [] Required := by
  refine splitGap ?_ step331051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step331052⟩, True.intro⟩, step331053⟩, step331054⟩, True.intro⟩, True.intro⟩, step331055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235325 : Forces 13 101 12 [1,8,0,11,7,0,0,6,4,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a4174c9314398834518828c2),(1,p 0x19314918a4134c831431882c518828c2),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step331056 : Forces 13 101 13 [1,8,0,0,7,11,0,6,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step395339 : Forces 13 101 14 [1,8,12,0,7,11,0,6,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step395340 : Forces 13 101 14 [1,8,12,13,7,11,0,6,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step395341 : Forces 13 101 14 [1,8,12,0,7,11,13,6,4,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c78c41852082902)] ?_
  decide +kernel

theorem step395342 : Forces 13 101 14 [1,8,12,0,7,11,0,6,4,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step331057 : Forces 13 101 13 [1,8,12,0,7,11,0,6,4,0,3,2] [] Required := by
  refine splitGap ?_ step395339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395340⟩, True.intro⟩, True.intro⟩, step395341⟩, True.intro⟩, True.intro⟩, step395342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395343 : Forces 13 101 14 [1,8,0,12,7,11,0,6,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step428806 : Forces 13 101 15 [1,8,13,12,7,11,0,6,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428807 : Forces 13 101 15 [1,8,13,12,7,11,14,6,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step428808 : Forces 13 101 15 [1,8,13,12,7,11,0,6,4,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step395344 : Forces 13 101 14 [1,8,13,12,7,11,0,6,4,0,3,2] [] Required := by
  refine splitGap ?_ step428806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428807⟩, True.intro⟩, True.intro⟩, step428808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395345 : Forces 13 101 14 [1,8,0,12,7,11,13,6,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step395346 : Forces 13 101 14 [1,8,0,12,7,11,0,6,4,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step331058 : Forces 13 101 13 [1,8,0,12,7,11,0,6,4,0,3,2] [] Required := by
  refine splitGap ?_ step395343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395344⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395345⟩, True.intro⟩, True.intro⟩, step395346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331059 : Forces 13 101 13 [1,8,0,0,7,11,12,6,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step331060 : Forces 13 101 13 [1,8,0,0,7,11,0,6,4,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step235326 : Forces 13 101 12 [1,8,0,0,7,11,0,6,4,0,3,2] [] Required := by
  refine splitGap ?_ step331056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331057⟩, step331058⟩, True.intro⟩, True.intro⟩, step331059⟩, True.intro⟩, True.intro⟩, step331060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235327 : Forces 13 101 12 [1,8,0,0,7,0,11,6,4,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992628f34518828c2),(834,p 0x18c61218c6)] ?_
  decide +kernel

theorem step235328 : Forces 13 101 12 [1,8,0,0,7,0,0,6,4,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step153752 : Forces 13 101 11 [1,8,0,0,7,0,0,6,4,0,3,2] [] Required := by
  refine splitGap ?_ step235323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235324⟩, step235325⟩, True.intro⟩, step235326⟩, step235327⟩, True.intro⟩, True.intro⟩, step235328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90496 : Forces 13 101 10 [1,8,0,0,7,0,0,6,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step153752
  decide +kernel

theorem step43485 : Forces 13 101 9 [1,8,0,0,7,0,0,6,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step90496
  decide +kernel

theorem step43486 : Forces 13 101 9 [1,0,8,0,7,0,0,6,4,0,3,2] [] Required := by
  refine priced 10004 [(244,p 0x32629231482e992628f1883162882),(244,p 0x32629231482e992628d1883162882),(244,p 0x32629231482a992628d1883162882),(244,p 0x326292314826990628d1883162882),(244,p 0x18c60a1082),(853,p 0xa1082)] ?_
  decide +kernel

theorem step43487 : Forces 13 101 9 [1,0,0,8,7,0,0,6,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062873105962882)] ?_
  decide +kernel

theorem step43488 : Forces 13 101 9 [1,0,0,0,7,8,0,6,4,0,3,2] [] Required := by
  refine priced 9999 [(444,p 0x32629231482649cc24e51e6962882),(223,p 0x32629231482649cc24e51a6922082),(222,p 0x32629231482649cc20e51a6922082),(222,p 0x32629231482649cc20e51a5922082),(445,p 0x38a1082)] ?_
  decide +kernel

theorem step43489 : Forces 13 101 9 [1,0,0,0,7,0,8,6,4,0,3,2] [] Required := by
  refine priced 9998 [(556,p 0x326292314818a39324c5227962882),(277,p 0x326292314818a39324c51e5962882),(1389,p 0x38a1082)] ?_
  decide +kernel

theorem step43490 : Forces 13 101 9 [1,0,0,0,7,0,0,6,4,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x4d320c51e5962882),(1,p 0x4d11cc51a4922082),(1,p 0x44f18c51638e1882)] ?_
  decide +kernel

theorem step19403 : Forces 13 101 8 [1,0,0,0,7,0,0,6,4,0,3,2] [] Required := by
  refine splitGap ?_ step43484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43485⟩, step43486⟩, step43487⟩, True.intro⟩, step43488⟩, step43489⟩, True.intro⟩, True.intro⟩, step43490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19404 : Forces 13 101 8 [1,0,0,0,0,7,0,6,4,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0x64c52462904c939889a6922082),(555,p 0x64c52462904c939889a5922082),(1111,p 0x739c59238a1082),(556,p 0x59238a1082)] ?_
  decide +kernel

theorem step19405 : Forces 13 101 8 [1,0,0,0,0,0,7,6,4,0,3,2] [] Required := by
  refine priced 9998 [(833,p 0x64c524629031472699e5962882),(834,p 0x1a59238a1082),(833,p 0x18c61238a1082)] ?_
  decide +kernel

theorem step19406 : Forces 13 101 8 [1,0,0,0,0,0,0,6,4,7,3,2] [] Required := by
  refine collision 7 9 9 11 10 ?_
  decide +kernel

theorem step8811 : Forces 13 101 7 [1,0,0,0,0,0,0,6,4,0,3,2] [] Required := by
  refine splitGap ?_ step19399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step19400⟩, step19401⟩, step19402⟩, step19403⟩, step19404⟩, step19405⟩, True.intro⟩, True.intro⟩, step19406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8812 : Forces 13 101 7 [1,0,0,0,0,0,0,0,4,6,3,2] [] Required := by
  refine priced 10000 [(238,p 0x32ca689e7962882),(238,p 0x329a279e7922082),(1667,p 0x2689e69638e1882)] ?_
  decide +kernel

end Pure13L101
