import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42419 : Forces 13 101 9 [1,0,0,0,4,0,6,0,7,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step149881 : Forces 13 101 11 [1,8,0,0,4,0,6,0,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step228677 : Forces 13 101 12 [1,8,10,0,4,0,6,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step322279 : Forces 13 101 13 [1,8,10,11,4,0,6,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step322280 : Forces 13 101 13 [1,8,10,11,4,12,6,0,7,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step322281 : Forces 13 101 13 [1,8,10,11,4,0,6,12,7,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step322282 : Forces 13 101 13 [1,8,10,11,4,0,6,0,7,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step228678 : Forces 13 101 12 [1,8,10,11,4,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step322279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322280⟩, True.intro⟩, step322281⟩, True.intro⟩, step322282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322283 : Forces 13 101 13 [1,8,10,0,4,11,6,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step322284 : Forces 13 101 13 [1,8,10,12,4,11,6,0,7,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step322285 : Forces 13 101 13 [1,8,10,0,4,11,6,12,7,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step322286 : Forces 13 101 13 [1,8,10,0,4,11,6,0,7,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step228679 : Forces 13 101 12 [1,8,10,0,4,11,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step322283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322284⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322285⟩, True.intro⟩, step322286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228680 : Forces 13 101 12 [1,8,10,0,4,0,6,11,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step228681 : Forces 13 101 12 [1,8,10,0,4,0,6,0,7,11,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step149882 : Forces 13 101 11 [1,8,10,0,4,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step228677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228678⟩, True.intro⟩, step228679⟩, True.intro⟩, step228680⟩, True.intro⟩, step228681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228682 : Forces 13 101 12 [1,8,0,10,4,0,6,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step322287 : Forces 13 101 13 [1,8,11,10,4,0,6,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step322288 : Forces 13 101 13 [1,8,11,10,4,12,6,0,7,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step322289 : Forces 13 101 13 [1,8,11,10,4,0,6,12,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step322290 : Forces 13 101 13 [1,8,11,10,4,0,6,0,7,12,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step228683 : Forces 13 101 12 [1,8,11,10,4,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step322287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322288⟩, True.intro⟩, step322289⟩, True.intro⟩, step322290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322291 : Forces 13 101 13 [1,8,0,10,4,11,6,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step322292 : Forces 13 101 13 [1,8,12,10,4,11,6,0,7,0,3,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step322293 : Forces 13 101 13 [1,8,0,10,4,11,6,12,7,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step322294 : Forces 13 101 13 [1,8,0,10,4,11,6,0,7,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step228684 : Forces 13 101 12 [1,8,0,10,4,11,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step322291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322293⟩, True.intro⟩, step322294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322295 : Forces 13 101 13 [1,8,0,10,4,0,6,11,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step389889 : Forces 13 101 14 [1,8,12,10,4,0,6,11,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step389890 : Forces 13 101 14 [1,8,12,10,4,13,6,11,7,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step389891 : Forces 13 101 14 [1,8,12,10,4,0,6,11,7,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step322296 : Forces 13 101 13 [1,8,12,10,4,0,6,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step389889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389890⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322297 : Forces 13 101 13 [1,8,0,10,4,12,6,11,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step322298 : Forces 13 101 13 [1,8,0,10,4,0,6,11,7,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step228685 : Forces 13 101 12 [1,8,0,10,4,0,6,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step322295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322296⟩, True.intro⟩, True.intro⟩, step322297⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228686 : Forces 13 101 12 [1,8,0,10,4,0,6,0,7,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step149883 : Forces 13 101 11 [1,8,0,10,4,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step228682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228683⟩, True.intro⟩, True.intro⟩, step228684⟩, True.intro⟩, step228685⟩, True.intro⟩, step228686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228687 : Forces 13 101 12 [1,8,0,0,4,10,6,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step228688 : Forces 13 101 12 [1,8,11,0,4,10,6,0,7,0,3,2] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step322299 : Forces 13 101 13 [1,8,0,11,4,10,6,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step322300 : Forces 13 101 13 [1,8,12,11,4,10,6,0,7,0,3,2] [] Required := by
  refine collision 1 3 4 7 20 ?_
  decide +kernel

theorem step322301 : Forces 13 101 13 [1,8,0,11,4,10,6,12,7,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step322302 : Forces 13 101 13 [1,8,0,11,4,10,6,0,7,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step228689 : Forces 13 101 12 [1,8,0,11,4,10,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step322299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322301⟩, True.intro⟩, step322302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322303 : Forces 13 101 13 [1,8,0,0,4,10,6,11,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step322304 : Forces 13 101 13 [1,8,12,0,4,10,6,11,7,0,3,2] [] Required := by
  refine collision 1 3 4 7 20 ?_
  decide +kernel

theorem step322305 : Forces 13 101 13 [1,8,0,12,4,10,6,11,7,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step322306 : Forces 13 101 13 [1,8,0,0,4,10,6,11,7,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step228690 : Forces 13 101 12 [1,8,0,0,4,10,6,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step322303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322304⟩, step322305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228691 : Forces 13 101 12 [1,8,0,0,4,10,6,0,7,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step149884 : Forces 13 101 11 [1,8,0,0,4,10,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step228687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228688⟩, step228689⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228690⟩, True.intro⟩, step228691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228692 : Forces 13 101 12 [1,8,0,0,4,0,6,10,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step322307 : Forces 13 101 13 [1,8,11,0,4,0,6,10,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step322308 : Forces 13 101 13 [1,8,11,12,4,0,6,10,7,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step322309 : Forces 13 101 13 [1,8,11,0,4,12,6,10,7,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step322310 : Forces 13 101 13 [1,8,11,0,4,0,6,10,7,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step228693 : Forces 13 101 12 [1,8,11,0,4,0,6,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step322307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322308⟩, True.intro⟩, step322309⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322311 : Forces 13 101 13 [1,8,0,11,4,0,6,10,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step322312 : Forces 13 101 13 [1,8,12,11,4,0,6,10,7,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step322313 : Forces 13 101 13 [1,8,0,11,4,12,6,10,7,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step322314 : Forces 13 101 13 [1,8,0,11,4,0,6,10,7,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step228694 : Forces 13 101 12 [1,8,0,11,4,0,6,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step322311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322312⟩, True.intro⟩, True.intro⟩, step322313⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228695 : Forces 13 101 12 [1,8,0,0,4,11,6,10,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step228696 : Forces 13 101 12 [1,8,0,0,4,0,6,10,7,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step149885 : Forces 13 101 11 [1,8,0,0,4,0,6,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step228692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228693⟩, step228694⟩, True.intro⟩, step228695⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149886 : Forces 13 101 11 [1,8,0,0,4,0,6,0,7,10,3,2] [] Required := by
  refine priced 4 [(1,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step87806 : Forces 13 101 10 [1,8,0,0,4,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step149881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149882⟩, step149883⟩, True.intro⟩, step149884⟩, True.intro⟩, step149885⟩, True.intro⟩, step149886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42420 : Forces 13 101 9 [1,8,0,0,4,0,6,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step87806
  decide +kernel

theorem step87807 : Forces 13 101 10 [1,0,8,0,4,0,6,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step228697 : Forces 13 101 12 [1,9,8,0,4,0,6,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step322315 : Forces 13 101 13 [1,9,8,11,4,0,6,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step322316 : Forces 13 101 13 [1,9,8,11,4,12,6,0,7,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step322317 : Forces 13 101 13 [1,9,8,11,4,0,6,12,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step322318 : Forces 13 101 13 [1,9,8,11,4,0,6,0,7,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step228698 : Forces 13 101 12 [1,9,8,11,4,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step322315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322316⟩, True.intro⟩, step322317⟩, True.intro⟩, step322318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228699 : Forces 13 101 12 [1,9,8,0,4,11,6,0,7,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step228700 : Forces 13 101 12 [1,9,8,0,4,0,6,11,7,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step228701 : Forces 13 101 12 [1,9,8,0,4,0,6,0,7,11,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step149887 : Forces 13 101 11 [1,9,8,0,4,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step228697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228698⟩, True.intro⟩, step228699⟩, True.intro⟩, step228700⟩, True.intro⟩, step228701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87808 : Forces 13 101 10 [1,9,8,0,4,0,6,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149887
  decide +kernel

theorem step87809 : Forces 13 101 10 [1,0,8,9,4,0,6,0,7,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314932520e4c8314398818c3162882),(1,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step149888 : Forces 13 101 11 [1,0,8,0,4,9,6,0,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step149889 : Forces 13 101 11 [1,10,8,0,4,9,6,0,7,0,3,2] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step149890 : Forces 13 101 11 [1,0,8,10,4,9,6,0,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step149891 : Forces 13 101 11 [1,0,8,0,4,9,6,10,7,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0xc98a48c520628e314618a29320831e3882),(416,p 0xc98a48d14830e1882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step149892 : Forces 13 101 11 [1,0,8,0,4,9,6,0,7,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step87810 : Forces 13 101 10 [1,0,8,0,4,9,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step149888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149889⟩, True.intro⟩, step149890⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149891⟩, True.intro⟩, step149892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87811 : Forces 13 101 10 [1,0,8,0,4,0,6,9,7,0,3,2] [] Required := by
  refine priced 9999 [(286,p 0x19314918a40c51c99262911c83162882),(285,p 0x19314918a40c51c992628f1883162882),(286,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step87812 : Forces 13 101 10 [1,0,8,0,4,0,6,0,7,9,3,2] [] Required := by
  refine priced 10001 [(139,p 0x64a41c78e628d1483162882),(555,p 0x64941c78e628d14830e1882),(417,p 0x4c841c78e628d14830e1882),(695,p 0x4c841c78e628b14830e1882),(555,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step42421 : Forces 13 101 9 [1,0,8,0,4,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step87807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87808⟩, True.intro⟩, step87809⟩, True.intro⟩, step87810⟩, True.intro⟩, step87811⟩, True.intro⟩, step87812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87813 : Forces 13 101 10 [1,0,0,8,4,0,6,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step228702 : Forces 13 101 12 [1,9,0,8,4,0,6,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step228703 : Forces 13 101 12 [1,9,11,8,4,0,6,0,7,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e4473143188),(1666,p 0x4210)] ?_
  decide +kernel

theorem step389892 : Forces 13 101 14 [1,9,0,8,4,11,6,0,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step389893 : Forces 13 101 14 [1,9,13,8,4,11,6,0,7,0,3,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step389894 : Forces 13 101 14 [1,9,0,8,4,11,6,13,7,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520628e3c518828c2),(834,p 0x18c6)] ?_
  decide +kernel

theorem step389895 : Forces 13 101 14 [1,9,0,8,4,11,6,0,7,13,3,2] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step322319 : Forces 13 101 13 [1,9,0,8,4,11,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step389892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389893⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389894⟩, True.intro⟩, step389895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228704 : Forces 13 101 12 [1,9,0,8,4,11,6,0,7,0,3,2] [] Required := by
  refine advance 3 5 ?_ step322319
  decide +kernel

theorem step389896 : Forces 13 101 14 [1,9,0,8,4,0,6,11,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step425862 : Forces 13 101 15 [1,9,13,8,4,0,6,11,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step425863 : Forces 13 101 15 [1,9,13,8,4,14,6,11,7,0,3,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step425864 : Forces 13 101 15 [1,9,13,8,4,0,6,11,7,14,3,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step389897 : Forces 13 101 14 [1,9,13,8,4,0,6,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step425862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389898 : Forces 13 101 14 [1,9,0,8,4,13,6,11,7,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step389899 : Forces 13 101 14 [1,9,0,8,4,0,6,11,7,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step322320 : Forces 13 101 13 [1,9,0,8,4,0,6,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step389896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389897⟩, True.intro⟩, True.intro⟩, step389898⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228705 : Forces 13 101 12 [1,9,0,8,4,0,6,11,7,0,3,2] [] Required := by
  refine advance 3 5 ?_ step322320
  decide +kernel

theorem step389900 : Forces 13 101 14 [1,9,0,8,4,0,6,0,7,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step389901 : Forces 13 101 14 [1,9,13,8,4,0,6,0,7,11,3,2] [] Required := by
  refine collision 0 3 8 12 23 ?_
  decide +kernel

theorem step389902 : Forces 13 101 14 [1,9,0,8,4,13,6,0,7,11,3,2] [] Required := by
  refine collision 4 7 8 12 23 ?_
  decide +kernel

theorem step389903 : Forces 13 101 14 [1,9,0,8,4,0,6,13,7,11,3,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step322321 : Forces 13 101 13 [1,9,0,8,4,0,6,0,7,11,3,2] [] Required := by
  refine splitGap ?_ step389900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389901⟩, True.intro⟩, True.intro⟩, step389902⟩, True.intro⟩, step389903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228706 : Forces 13 101 12 [1,9,0,8,4,0,6,0,7,11,3,2] [] Required := by
  refine advance 3 5 ?_ step322321
  decide +kernel

theorem step149893 : Forces 13 101 11 [1,9,0,8,4,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step228702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228703⟩, True.intro⟩, True.intro⟩, step228704⟩, True.intro⟩, step228705⟩, True.intro⟩, step228706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87814 : Forces 13 101 10 [1,9,0,8,4,0,6,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149893
  decide +kernel

theorem step87815 : Forces 13 101 10 [1,0,9,8,4,0,6,0,7,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314932520e4c8314398818c3162882),(1,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step87816 : Forces 13 101 10 [1,0,0,8,4,9,6,0,7,0,3,2] [] Required := by
  refine priced 5002 [(166,p 0x19314932620e290612828941079a3082),(379,p 0x64c52499283884185922082),(95,p 0x3262924c841c48a1082)] ?_
  decide +kernel

theorem step87817 : Forces 13 101 10 [1,0,0,8,4,0,6,9,7,0,3,2] [] Required := by
  refine priced 10000 [(909,p 0x19314918a40b51c99062883106962882),(455,p 0x48a1082)] ?_
  decide +kernel

theorem step87818 : Forces 13 101 10 [1,0,0,8,4,0,6,0,7,9,3,2] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step42422 : Forces 13 101 9 [1,0,0,8,4,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step87813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87814⟩, step87815⟩, True.intro⟩, True.intro⟩, step87816⟩, True.intro⟩, step87817⟩, True.intro⟩, step87818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87819 : Forces 13 101 10 [1,0,0,0,4,8,6,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step228707 : Forces 13 101 12 [1,9,0,0,4,8,6,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step389904 : Forces 13 101 14 [1,9,11,0,4,8,6,0,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step389905 : Forces 13 101 14 [1,9,11,13,4,8,6,0,7,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step389906 : Forces 13 101 14 [1,9,11,0,4,8,6,13,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step389907 : Forces 13 101 14 [1,9,11,0,4,8,6,0,7,13,3,2] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step322322 : Forces 13 101 13 [1,9,11,0,4,8,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step389904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389905⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389906⟩, True.intro⟩, step389907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228708 : Forces 13 101 12 [1,9,11,0,4,8,6,0,7,0,3,2] [] Required := by
  refine advance 4 6 ?_ step322322
  decide +kernel

theorem step389908 : Forces 13 101 14 [1,9,0,11,4,8,6,0,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step389909 : Forces 13 101 14 [1,9,13,11,4,8,6,0,7,0,3,2] [] Required := by
  refine collision 0 3 3 6 23 ?_
  decide +kernel

theorem step389910 : Forces 13 101 14 [1,9,0,11,4,8,6,13,7,0,3,2] [] Required := by
  refine priced 9999 [(952,p 0x64c524629034518828c2),(477,p 0xc52818c6)] ?_
  decide +kernel

theorem step389911 : Forces 13 101 14 [1,9,0,11,4,8,6,0,7,13,3,2] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step322323 : Forces 13 101 13 [1,9,0,11,4,8,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step389908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389909⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389910⟩, True.intro⟩, step389911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228709 : Forces 13 101 12 [1,9,0,11,4,8,6,0,7,0,3,2] [] Required := by
  refine advance 4 6 ?_ step322323
  decide +kernel

theorem step228710 : Forces 13 101 12 [1,9,0,0,4,8,6,11,7,0,3,2] [] Required := by
  refine collision 4 7 7 9 18 ?_
  decide +kernel

theorem step228711 : Forces 13 101 12 [1,9,0,0,4,8,6,0,7,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step149894 : Forces 13 101 11 [1,9,0,0,4,8,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step228707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228708⟩, step228709⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228710⟩, True.intro⟩, step228711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87820 : Forces 13 101 10 [1,9,0,0,4,8,6,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149894
  decide +kernel

theorem step149895 : Forces 13 101 11 [1,0,9,0,4,8,6,0,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step389912 : Forces 13 101 14 [1,10,9,0,4,8,6,0,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step389913 : Forces 13 101 14 [1,10,9,13,4,8,6,0,7,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x64c524a9483894184a0a),(2,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step389914 : Forces 13 101 14 [1,10,9,0,4,8,6,13,7,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step389915 : Forces 13 101 14 [1,10,9,0,4,8,6,0,7,13,3,2] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step322324 : Forces 13 101 13 [1,10,9,0,4,8,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step389912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389913⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389914⟩, True.intro⟩, step389915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228712 : Forces 13 101 12 [1,10,9,0,4,8,6,0,7,0,3,2] [] Required := by
  refine advance 4 6 ?_ step322324
  decide +kernel

theorem step149896 : Forces 13 101 11 [1,10,9,0,4,8,6,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step228712
  decide +kernel

theorem step149897 : Forces 13 101 11 [1,0,9,10,4,8,6,0,7,0,3,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step149898 : Forces 13 101 11 [1,0,9,0,4,8,6,10,7,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0xc98a48c520628e314618a29320831e3882),(416,p 0xc98a48d14830e1882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step149899 : Forces 13 101 11 [1,0,9,0,4,8,6,0,7,10,3,2] [] Required := by
  refine priced 16 [(3,p 0x13210710830b14830e1882),(1,p 0x890838910830e1882),(2,p 0x84202108)] ?_
  decide +kernel

theorem step87821 : Forces 13 101 10 [1,0,9,0,4,8,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step149895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149896⟩, True.intro⟩, step149897⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149898⟩, True.intro⟩, step149899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87822 : Forces 13 101 10 [1,0,0,9,4,8,6,0,7,0,3,2] [] Required := by
  refine priced 5002 [(166,p 0x19314932620e290612828941079a3082),(379,p 0x64c52499283884185922082),(95,p 0x3262924c841c48a1082)] ?_
  decide +kernel

theorem step87823 : Forces 13 101 10 [1,0,0,0,4,8,6,9,7,0,3,2] [] Required := by
  refine priced 10007 [(455,p 0x19314918a40c51c628c31452689e3882),(227,p 0x3262922d481e58e1882),(1591,p 0x38a1082)] ?_
  decide +kernel

theorem step87824 : Forces 13 101 10 [1,0,0,0,4,8,6,0,7,9,3,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step42423 : Forces 13 101 9 [1,0,0,0,4,8,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step87819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87820⟩, step87821⟩, step87822⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87823⟩, True.intro⟩, step87824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42424 : Forces 13 101 9 [1,0,0,0,4,0,6,8,7,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x326292314816a39324c51e6962882)] ?_
  decide +kernel

theorem step42425 : Forces 13 101 9 [1,0,0,0,4,0,6,0,7,8,3,2] [] Required := by
  refine priced 10001 [(1429,p 0xa92838f1cc51a58e1882),(714,p 0x990838f18c51638e1882),(714,p 0x421018c61638a1082)] ?_
  decide +kernel

theorem step19161 : Forces 13 101 8 [1,0,0,0,4,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step42419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42420⟩, step42421⟩, step42422⟩, True.intro⟩, step42423⟩, True.intro⟩, step42424⟩, True.intro⟩, step42425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42426 : Forces 13 101 9 [1,0,0,0,4,0,6,0,0,7,3,2] [8] Required := by
  refine priced 18 [(1,p 0x32c92839320c51e5962882),(1,p 0x3299283911cc51a4922082),(1,p 0x26990838f18c51638e1882)] ?_
  decide +kernel

theorem step228713 : Forces 13 101 12 [1,8,0,0,4,0,6,0,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step389916 : Forces 13 101 14 [1,8,11,0,4,0,6,0,0,7,3,2] [13] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step425865 : Forces 13 101 15 [1,8,11,13,4,0,6,0,0,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c83143988),(1,p 0xca64a0e4473143188),(1,p 0x4d321071e318a)] ?_
  decide +kernel

theorem step425866 : Forces 13 101 15 [1,8,11,13,4,14,6,0,0,7,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step425867 : Forces 13 101 15 [1,8,11,13,4,0,6,14,0,7,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step425868 : Forces 13 101 15 [1,8,11,13,4,0,6,0,14,7,3,2] [] Required := by
  refine collision 2 4 8 11 24 ?_
  decide +kernel

theorem step389917 : Forces 13 101 14 [1,8,11,13,4,0,6,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step425865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425866⟩, True.intro⟩, step425867⟩, step425868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389918 : Forces 13 101 14 [1,8,11,0,4,13,6,0,0,7,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step389919 : Forces 13 101 14 [1,8,11,0,4,0,6,13,0,7,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step389920 : Forces 13 101 14 [1,8,11,0,4,0,6,0,13,7,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step322325 : Forces 13 101 13 [1,8,11,0,4,0,6,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step389916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389917⟩, True.intro⟩, step389918⟩, True.intro⟩, step389919⟩, step389920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228714 : Forces 13 101 12 [1,8,11,0,4,0,6,0,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step322325
  decide +kernel

theorem step228715 : Forces 13 101 12 [1,8,0,11,4,0,6,0,0,7,3,2] [] Required := by
  refine priced 1 [(1,p 0x990840631818c6)] ?_
  decide +kernel

theorem step228716 : Forces 13 101 12 [1,8,0,0,4,11,6,0,0,7,3,2] [] Required := by
  refine priced 8 [(1,p 0x32890838b1c318818c2),(1,p 0x2a890838b1c318818c2),(2,p 0x4d121071618c6)] ?_
  decide +kernel

theorem step389921 : Forces 13 101 14 [1,8,0,0,4,0,6,11,0,7,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step425869 : Forces 13 101 15 [1,8,13,0,4,0,6,11,0,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step442078 : Forces 13 101 16 [1,8,13,14,4,0,6,11,0,7,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step442079 : Forces 13 101 16 [1,8,13,14,4,15,6,11,0,7,3,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step442080 : Forces 13 101 16 [1,8,13,14,4,0,6,11,15,7,3,2] [] Required := by
  refine collision 2 4 8 12 27 ?_
  decide +kernel

theorem step425870 : Forces 13 101 15 [1,8,13,14,4,0,6,11,0,7,3,2] [] Required := by
  refine splitGap ?_ step442078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442079⟩, True.intro⟩, True.intro⟩, step442080⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442081 : Forces 13 101 16 [1,8,13,0,4,14,6,11,0,7,3,2] [15] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step448586 : Forces 13 101 17 [1,8,13,15,4,14,6,11,0,7,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step448587 : Forces 13 101 17 [1,8,13,15,4,14,6,11,16,7,3,2] [] Required := by
  refine collision 2 4 8 12 28 ?_
  decide +kernel

theorem step442082 : Forces 13 101 16 [1,8,13,15,4,14,6,11,0,7,3,2] [] Required := by
  refine splitGap ?_ step448586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448587⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442083 : Forces 13 101 16 [1,8,13,0,4,14,6,11,15,7,3,2] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step425871 : Forces 13 101 15 [1,8,13,0,4,14,6,11,0,7,3,2] [] Required := by
  refine splitGap ?_ step442081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425872 : Forces 13 101 15 [1,8,13,0,4,0,6,11,14,7,3,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step389922 : Forces 13 101 14 [1,8,13,0,4,0,6,11,0,7,3,2] [] Required := by
  refine splitGap ?_ step425869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425870⟩, True.intro⟩, step425871⟩, True.intro⟩, True.intro⟩, step425872⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389923 : Forces 13 101 14 [1,8,0,13,4,0,6,11,0,7,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step389924 : Forces 13 101 14 [1,8,0,0,4,13,6,11,0,7,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step425873 : Forces 13 101 15 [1,8,0,0,4,0,6,11,13,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step425874 : Forces 13 101 15 [1,8,14,0,4,0,6,11,13,7,3,2] [] Required := by
  refine collision 0 3 8 11 23 ?_
  decide +kernel

theorem step442084 : Forces 13 101 16 [1,8,0,14,4,0,6,11,13,7,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step442085 : Forces 13 101 16 [1,8,15,14,4,0,6,11,13,7,3,2] [] Required := by
  refine collision 1 3 8 11 23 ?_
  decide +kernel

theorem step442086 : Forces 13 101 16 [1,8,0,14,4,15,6,11,13,7,3,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step425875 : Forces 13 101 15 [1,8,0,14,4,0,6,11,13,7,3,2] [] Required := by
  refine splitGap ?_ step442084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442085⟩, True.intro⟩, True.intro⟩, step442086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425876 : Forces 13 101 15 [1,8,0,0,4,14,6,11,13,7,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step389925 : Forces 13 101 14 [1,8,0,0,4,0,6,11,13,7,3,2] [] Required := by
  refine splitGap ?_ step425873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425874⟩, step425875⟩, True.intro⟩, step425876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322326 : Forces 13 101 13 [1,8,0,0,4,0,6,11,0,7,3,2] [] Required := by
  refine splitGap ?_ step389921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389922⟩, step389923⟩, True.intro⟩, step389924⟩, True.intro⟩, True.intro⟩, step389925⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228717 : Forces 13 101 12 [1,8,0,0,4,0,6,11,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step322326
  decide +kernel

theorem step228718 : Forces 13 101 12 [1,8,0,0,4,0,6,0,11,7,3,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step149900 : Forces 13 101 11 [1,8,0,0,4,0,6,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step228713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228714⟩, step228715⟩, True.intro⟩, step228716⟩, True.intro⟩, step228717⟩, step228718⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87825 : Forces 13 101 10 [1,8,0,0,4,0,6,0,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step149900
  decide +kernel

theorem step42427 : Forces 13 101 9 [1,8,0,0,4,0,6,0,0,7,3,2] [] Required := by
  refine advance 0 2 ?_ step87825
  decide +kernel

theorem step87826 : Forces 13 101 10 [1,0,8,0,4,0,6,0,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step87827 : Forces 13 101 10 [1,9,8,0,4,0,6,0,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step87828 : Forces 13 101 10 [1,0,8,9,4,0,6,0,0,7,3,2] [] Required := by
  refine priced 10000 [(417,p 0xcb2620e448314398818c3162882),(416,p 0xcae4a0e448314398818c3162882),(834,p 0x2a890838f18c50e1882)] ?_
  decide +kernel

theorem step87829 : Forces 13 101 10 [1,0,8,0,4,9,6,0,0,7,3,2] [] Required := by
  refine priced 10000 [(833,p 0x653210710830d14830e1882),(834,p 0x5d3210710830b14830e1882),(833,p 0x553210710830b10830e1882)] ?_
  decide +kernel

theorem step228719 : Forces 13 101 12 [1,0,8,0,4,0,6,9,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step228720 : Forces 13 101 12 [1,11,8,0,4,0,6,9,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step228721 : Forces 13 101 12 [1,0,8,11,4,0,6,9,0,7,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step228722 : Forces 13 101 12 [1,0,8,0,4,11,6,9,0,7,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step228723 : Forces 13 101 12 [1,0,8,0,4,0,6,9,11,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step149901 : Forces 13 101 11 [1,0,8,0,4,0,6,9,0,7,3,2] [] Required := by
  refine splitGap ?_ step228719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step228720⟩, True.intro⟩, step228721⟩, True.intro⟩, step228722⟩, True.intro⟩, True.intro⟩, step228723⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87830 : Forces 13 101 10 [1,0,8,0,4,0,6,9,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step149901
  decide +kernel

theorem step87831 : Forces 13 101 10 [1,0,8,0,4,0,6,0,9,7,3,2] [] Required := by
  refine priced 10001 [(139,p 0x64a41c78e628d1483162882),(555,p 0x64941c78e628d14830e1882),(417,p 0x4c841c78e628d14830e1882),(695,p 0x4c841c78e628b14830e1882),(555,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step42428 : Forces 13 101 9 [1,0,8,0,4,0,6,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step87826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87827⟩, True.intro⟩, step87828⟩, True.intro⟩, step87829⟩, True.intro⟩, step87830⟩, step87831⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42429 : Forces 13 101 9 [1,0,0,8,4,0,6,0,0,7,3,2] [] Required := by
  refine collision 3 5 9 12 12 ?_
  decide +kernel

theorem step42430 : Forces 13 101 9 [1,0,0,0,4,8,6,0,0,7,3,2] [] Required := by
  refine collision 4 6 9 12 12 ?_
  decide +kernel

theorem step87832 : Forces 13 101 10 [1,0,0,0,4,0,6,8,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x19312812939320c51e5962882),(1,p 0x1925281293911cc51a4922082),(1,p 0x992940f18c51638e1882)] ?_
  decide +kernel

theorem step87833 : Forces 13 101 10 [1,9,0,0,4,0,6,8,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step228724 : Forces 13 101 12 [1,0,9,0,4,0,6,8,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step228725 : Forces 13 101 12 [1,11,9,0,4,0,6,8,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step228726 : Forces 13 101 12 [1,0,9,11,4,0,6,8,0,7,3,2] [] Required := by
  refine priced 10004 [(217,p 0x64c4a0624e4c831441881cc3162882),(653,p 0x64c4a05a4e448314398818c3162882),(1521,p 0x18c60a1082)] ?_
  decide +kernel

theorem step228727 : Forces 13 101 12 [1,0,9,0,4,11,6,8,0,7,3,2] [] Required := by
  refine priced 40 [(2,p 0x64c4a0624e25261292911c83162882),(7,p 0x4a5214840a1082),(5,p 0x25290a1082)] ?_
  decide +kernel

theorem step228728 : Forces 13 101 12 [1,0,9,0,4,0,6,8,11,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step149902 : Forces 13 101 11 [1,0,9,0,4,0,6,8,0,7,3,2] [] Required := by
  refine splitGap ?_ step228724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step228725⟩, True.intro⟩, step228726⟩, True.intro⟩, step228727⟩, True.intro⟩, True.intro⟩, step228728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87834 : Forces 13 101 10 [1,0,9,0,4,0,6,8,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step149902
  decide +kernel

theorem step87835 : Forces 13 101 10 [1,0,0,9,4,0,6,8,0,7,3,2] [] Required := by
  refine priced 9998 [(833,p 0xc98940c49c89062873106962882),(834,p 0x34631438a1082),(833,p 0x631838a1082)] ?_
  decide +kernel

theorem step87836 : Forces 13 101 10 [1,0,0,0,4,9,6,8,0,7,3,2] [] Required := by
  refine priced 16 [(1,p 0x64c4a0624e2d26226922082),(1,p 0x25291238a1082),(4,p 0x1238a1082)] ?_
  decide +kernel

theorem step87837 : Forces 13 101 10 [1,0,0,0,4,0,6,8,9,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x1320c51e5962882),(1,p 0x111cc51a4922082),(1,p 0xf18c51638e1882)] ?_
  decide +kernel

theorem step42431 : Forces 13 101 9 [1,0,0,0,4,0,6,8,0,7,3,2] [] Required := by
  refine splitGap ?_ step87832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87833⟩, step87834⟩, step87835⟩, True.intro⟩, step87836⟩, True.intro⟩, True.intro⟩, step87837⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42432 : Forces 13 101 9 [1,0,0,0,4,0,6,0,8,7,3,2] [] Required := by
  refine priced 10001 [(1429,p 0xa92838f1cc51a58e1882),(714,p 0x990838f18c51638e1882),(714,p 0x421018c61638a1082)] ?_
  decide +kernel

theorem step19162 : Forces 13 101 8 [1,0,0,0,4,0,6,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step42426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42427⟩, step42428⟩, step42429⟩, True.intro⟩, step42430⟩, True.intro⟩, step42431⟩, step42432⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19163 : Forces 13 101 8 [1,0,0,0,4,0,0,6,0,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d320c51e5962882),(1,p 0xcb24a504d11cc51a4922082),(1,p 0xca64a5044f18c51638e1882)] ?_
  decide +kernel

end Pure13L101
