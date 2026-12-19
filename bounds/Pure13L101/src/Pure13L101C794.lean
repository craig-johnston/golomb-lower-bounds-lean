import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31821 : Forces 13 101 9 [1,3,0,5,7,0,0,0,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262926534c831439882c518828c2),(1,p 0xcb262924d3447314318824418820c2),(1,p 0x19314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step31822 : Forces 13 101 9 [1,3,8,5,7,0,0,0,6,0,0,2] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step67489 : Forces 13 101 10 [1,3,0,5,7,8,0,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314932992730839439c82c518828c2),(1,p 0x32c98a4934c839839ca24418820c2),(1,p 0x64c5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step67490 : Forces 13 101 10 [1,3,9,5,7,8,0,0,6,0,0,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step67491 : Forces 13 101 10 [1,3,0,5,7,8,9,0,6,0,0,2] [] Required := by
  refine priced 10003 [(667,p 0x32c98a4992907128309414420834618830c2),(222,p 0xcb2629254941c420c2c518828c2),(1667,p 0x325294)] ?_
  decide +kernel

theorem step67492 : Forces 13 101 10 [1,3,0,5,7,8,0,9,6,0,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step67493 : Forces 13 101 10 [1,3,0,5,7,8,0,0,6,9,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step123435 : Forces 13 101 11 [1,3,0,5,7,8,0,0,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step123436 : Forces 13 101 11 [1,3,10,5,7,8,0,0,6,0,9,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step123437 : Forces 13 101 11 [1,3,0,5,7,8,10,0,6,0,9,2] [] Required := by
  refine priced 10003 [(667,p 0xc98a4992907128309414420834618830c2),(222,p 0x32629254941c420c2c518828c2),(1778,p 0x5294)] ?_
  decide +kernel

theorem step123438 : Forces 13 101 11 [1,3,0,5,7,8,0,10,6,0,9,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520a94730939441c834618830c2),(277,p 0xc98a48c520a92730839439c834618830c2),(1111,p 0x5294)] ?_
  decide +kernel

theorem step367024 : Forces 13 101 14 [1,3,0,5,7,8,0,0,6,10,9,2] [13] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step367025 : Forces 13 101 14 [1,3,13,5,7,8,0,0,6,10,9,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step367026 : Forces 13 101 14 [1,3,0,5,7,8,13,0,6,10,9,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step367027 : Forces 13 101 14 [1,3,0,5,7,8,0,13,6,10,9,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step286544 : Forces 13 101 13 [1,3,0,5,7,8,0,0,6,10,9,2] [] Required := by
  refine splitGap ?_ step367024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367025⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367026⟩, step367027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197107 : Forces 13 101 12 [1,3,0,5,7,8,0,0,6,10,9,2] [] Required := by
  refine advance 3 5 ?_ step286544
  decide +kernel

theorem step123439 : Forces 13 101 11 [1,3,0,5,7,8,0,0,6,10,9,2] [] Required := by
  refine advance 10 12 ?_ step197107
  decide +kernel

theorem step67494 : Forces 13 101 10 [1,3,0,5,7,8,0,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step123435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123436⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123437⟩, step123438⟩, True.intro⟩, step123439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31823 : Forces 13 101 9 [1,3,0,5,7,8,0,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step67489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67490⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67491⟩, step67492⟩, True.intro⟩, step67493⟩, step67494⟩, True.intro⟩
  decide +kernel

theorem step67495 : Forces 13 101 10 [1,3,0,5,7,0,8,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831439882c518828c2),(1,p 0x6593149264a0e447314318824418820c2),(1,p 0xc98a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step67496 : Forces 13 101 10 [1,3,9,5,7,0,8,0,6,0,0,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step67497 : Forces 13 101 10 [1,3,0,5,7,9,8,0,6,0,0,2] [] Required := by
  refine priced 10003 [(667,p 0x32c98a4992907128309414420834618830c2),(222,p 0xcb2629254941c420c2c518828c2),(1667,p 0x325294)] ?_
  decide +kernel

theorem step67498 : Forces 13 101 10 [1,3,0,5,7,0,8,9,6,0,0,2] [] Required := by
  refine priced 10002 [(124,p 0x32c98a48c520528e4c931449883c618830c2),(839,p 0x32c98a48c520528e4c831439882c518828c2),(93,p 0xcb252923c731431882c518828c2)] ?_
  decide +kernel

theorem step123440 : Forces 13 101 11 [1,3,0,5,7,0,8,0,6,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step123441 : Forces 13 101 11 [1,3,10,5,7,0,8,0,6,9,0,2] [] Required := by
  refine collision 2 4 8 10 15 ?_
  decide +kernel

theorem step197108 : Forces 13 101 12 [1,3,0,5,7,10,8,0,6,9,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step197109 : Forces 13 101 12 [1,3,11,5,7,10,8,0,6,9,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step197110 : Forces 13 101 12 [1,3,0,5,7,10,8,11,6,9,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step197111 : Forces 13 101 12 [1,3,0,5,7,10,8,0,6,9,11,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step123442 : Forces 13 101 11 [1,3,0,5,7,10,8,0,6,9,0,2] [] Required := by
  refine splitGap ?_ step197108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197109⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197110⟩, True.intro⟩, True.intro⟩, step197111⟩, True.intro⟩
  decide +kernel

theorem step123443 : Forces 13 101 11 [1,3,0,5,7,0,8,10,6,9,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step123444 : Forces 13 101 11 [1,3,0,5,7,0,8,0,6,9,10,2] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step67499 : Forces 13 101 10 [1,3,0,5,7,0,8,0,6,9,0,2] [] Required := by
  refine splitGap ?_ step123440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123441⟩, True.intro⟩, True.intro⟩, step123442⟩, True.intro⟩, step123443⟩, True.intro⟩, True.intro⟩, step123444⟩, True.intro⟩
  decide +kernel

theorem step123445 : Forces 13 101 11 [1,3,0,5,7,0,8,0,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step123446 : Forces 13 101 11 [1,3,10,5,7,0,8,0,6,0,9,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step367028 : Forces 13 101 14 [1,3,0,5,7,10,8,0,6,0,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step367029 : Forces 13 101 14 [1,3,13,5,7,10,8,0,6,0,9,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step367030 : Forces 13 101 14 [1,3,0,5,7,10,8,13,6,0,9,2] [] Required := by
  refine priced 9999 [(233,p 0xc98a48c5205a8e3c618830c2),(465,p 0xc98a48c5205a8e34518828c2),(232,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step367031 : Forces 13 101 14 [1,3,0,5,7,10,8,0,6,13,9,2] [] Required := by
  refine collision 3 6 9 11 22 ?_
  decide +kernel

theorem step286545 : Forces 13 101 13 [1,3,0,5,7,10,8,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step367028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367030⟩, True.intro⟩, step367031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197112 : Forces 13 101 12 [1,3,0,5,7,10,8,0,6,0,9,2] [] Required := by
  refine advance 3 5 ?_ step286545
  decide +kernel

theorem step123447 : Forces 13 101 11 [1,3,0,5,7,10,8,0,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step197112
  decide +kernel

theorem step123448 : Forces 13 101 11 [1,3,0,5,7,0,8,10,6,0,9,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step367032 : Forces 13 101 14 [1,3,0,5,7,0,8,0,6,10,9,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step367033 : Forces 13 101 14 [1,3,13,5,7,0,8,0,6,10,9,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step367034 : Forces 13 101 14 [1,3,0,5,7,13,8,0,6,10,9,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step367035 : Forces 13 101 14 [1,3,0,5,7,0,8,13,6,10,9,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step286546 : Forces 13 101 13 [1,3,0,5,7,0,8,0,6,10,9,2] [] Required := by
  refine splitGap ?_ step367032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367033⟩, True.intro⟩, True.intro⟩, step367034⟩, True.intro⟩, step367035⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197113 : Forces 13 101 12 [1,3,0,5,7,0,8,0,6,10,9,2] [] Required := by
  refine advance 3 5 ?_ step286546
  decide +kernel

theorem step123449 : Forces 13 101 11 [1,3,0,5,7,0,8,0,6,10,9,2] [] Required := by
  refine advance 10 12 ?_ step197113
  decide +kernel

theorem step67500 : Forces 13 101 10 [1,3,0,5,7,0,8,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step123445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123446⟩, True.intro⟩, True.intro⟩, step123447⟩, True.intro⟩, step123448⟩, True.intro⟩, step123449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31824 : Forces 13 101 9 [1,3,0,5,7,0,8,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step67495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67496⟩, True.intro⟩, True.intro⟩, step67497⟩, True.intro⟩, step67498⟩, True.intro⟩, step67499⟩, step67500⟩, True.intro⟩
  decide +kernel

theorem step31825 : Forces 13 101 9 [1,3,0,5,7,0,0,8,6,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x659314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step67501 : Forces 13 101 10 [1,3,0,5,7,0,0,0,6,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d26534c831439882c518828c2),(1,p 0x64c5a862d24d3447314318824418820c2),(1,p 0x19316a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step67502 : Forces 13 101 10 [1,3,9,5,7,0,0,0,6,8,0,2] [] Required := by
  refine collision 2 4 8 10 14 ?_
  decide +kernel

theorem step123450 : Forces 13 101 11 [1,3,0,5,7,9,0,0,6,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step123451 : Forces 13 101 11 [1,3,10,5,7,9,0,0,6,8,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step197114 : Forces 13 101 12 [1,3,0,5,7,9,10,0,6,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step197115 : Forces 13 101 12 [1,3,11,5,7,9,10,0,6,8,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step197116 : Forces 13 101 12 [1,3,0,5,7,9,10,11,6,8,0,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step197117 : Forces 13 101 12 [1,3,0,5,7,9,10,0,6,8,11,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step123452 : Forces 13 101 11 [1,3,0,5,7,9,10,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step197114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197115⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197116⟩, True.intro⟩, True.intro⟩, step197117⟩, True.intro⟩
  decide +kernel

theorem step123453 : Forces 13 101 11 [1,3,0,5,7,9,0,10,6,8,0,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step123454 : Forces 13 101 11 [1,3,0,5,7,9,0,0,6,8,10,2] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step67503 : Forces 13 101 10 [1,3,0,5,7,9,0,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step123450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123451⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123452⟩, step123453⟩, True.intro⟩, True.intro⟩, step123454⟩, True.intro⟩
  decide +kernel

theorem step123455 : Forces 13 101 11 [1,3,0,5,7,0,9,0,6,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step123456 : Forces 13 101 11 [1,3,10,5,7,0,9,0,6,8,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step197118 : Forces 13 101 12 [1,3,0,5,7,10,9,0,6,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step197119 : Forces 13 101 12 [1,3,11,5,7,10,9,0,6,8,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step197120 : Forces 13 101 12 [1,3,0,5,7,10,9,11,6,8,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step197121 : Forces 13 101 12 [1,3,0,5,7,10,9,0,6,8,11,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step123457 : Forces 13 101 11 [1,3,0,5,7,10,9,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step197118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197120⟩, True.intro⟩, True.intro⟩, step197121⟩, True.intro⟩
  decide +kernel

theorem step123458 : Forces 13 101 11 [1,3,0,5,7,0,9,10,6,8,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step123459 : Forces 13 101 11 [1,3,0,5,7,0,9,0,6,8,10,2] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step67504 : Forces 13 101 10 [1,3,0,5,7,0,9,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step123455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123456⟩, True.intro⟩, True.intro⟩, step123457⟩, True.intro⟩, step123458⟩, True.intro⟩, True.intro⟩, step123459⟩, True.intro⟩
  decide +kernel

theorem step67505 : Forces 13 101 10 [1,3,0,5,7,0,0,9,6,8,0,2] [] Required := by
  refine priced 10000 [(741,p 0x3262d4316918b4154c831439882c518828c2),(370,p 0x3262d4316918b41544731431882c518828c2),(1111,p 0xb5ac318c)] ?_
  decide +kernel

theorem step123460 : Forces 13 101 11 [1,3,0,5,7,0,0,0,6,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x6534c831439882c518828c2),(1,p 0x4d3447314318824418820c2),(1,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step123461 : Forces 13 101 11 [1,3,10,5,7,0,0,0,6,8,9,2] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step123462 : Forces 13 101 11 [1,3,0,5,7,10,0,0,6,8,9,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step123463 : Forces 13 101 11 [1,3,0,5,7,0,10,0,6,8,9,2] [] Required := by
  refine priced 9 [(1,p 0x32520e44731439882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step123464 : Forces 13 101 11 [1,3,0,5,7,0,0,10,6,8,9,2] [] Required := by
  refine priced 9 [(1,p 0x1544831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step67506 : Forces 13 101 10 [1,3,0,5,7,0,0,0,6,8,9,2] [] Required := by
  refine splitGap ?_ step123460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123461⟩, True.intro⟩, True.intro⟩, step123462⟩, step123463⟩, step123464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31826 : Forces 13 101 9 [1,3,0,5,7,0,0,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step67501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67502⟩, True.intro⟩, True.intro⟩, step67503⟩, step67504⟩, step67505⟩, True.intro⟩, True.intro⟩, step67506⟩, True.intro⟩
  decide +kernel

theorem step67507 : Forces 13 101 10 [1,3,0,5,7,0,0,0,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step67508 : Forces 13 101 10 [1,3,9,5,7,0,0,0,6,0,8,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step197122 : Forces 13 101 12 [1,3,0,5,7,9,0,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step197123 : Forces 13 101 12 [1,3,11,5,7,9,0,0,6,0,8,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step367036 : Forces 13 101 14 [1,3,0,5,7,9,11,0,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step367037 : Forces 13 101 14 [1,3,13,5,7,9,11,0,6,0,8,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step413136 : Forces 13 101 15 [1,3,0,5,7,9,11,13,6,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413137 : Forces 13 101 15 [1,3,14,5,7,9,11,13,6,0,8,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step413138 : Forces 13 101 15 [1,3,0,5,7,9,11,13,6,14,8,2] [] Required := by
  refine collision 6 8 9 12 24 ?_
  decide +kernel

theorem step367038 : Forces 13 101 14 [1,3,0,5,7,9,11,13,6,0,8,2] [] Required := by
  refine splitGap ?_ step413136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367039 : Forces 13 101 14 [1,3,0,5,7,9,11,0,6,13,8,2] [] Required := by
  refine collision 3 6 9 11 21 ?_
  decide +kernel

theorem step286547 : Forces 13 101 13 [1,3,0,5,7,9,11,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step367036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367038⟩, True.intro⟩, step367039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197124 : Forces 13 101 12 [1,3,0,5,7,9,11,0,6,0,8,2] [] Required := by
  refine advance 3 5 ?_ step286547
  decide +kernel

theorem step367040 : Forces 13 101 14 [1,3,0,5,7,9,0,11,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step367041 : Forces 13 101 14 [1,3,13,5,7,9,0,11,6,0,8,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step367042 : Forces 13 101 14 [1,3,0,5,7,9,13,11,6,0,8,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520528e34618830c2)] ?_
  decide +kernel

theorem step367043 : Forces 13 101 14 [1,3,0,5,7,9,0,11,6,13,8,2] [] Required := by
  refine collision 3 6 9 11 21 ?_
  decide +kernel

theorem step286548 : Forces 13 101 13 [1,3,0,5,7,9,0,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step367040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367041⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367042⟩, True.intro⟩, True.intro⟩, step367043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197125 : Forces 13 101 12 [1,3,0,5,7,9,0,11,6,0,8,2] [] Required := by
  refine advance 3 5 ?_ step286548
  decide +kernel

theorem step197126 : Forces 13 101 12 [1,3,0,5,7,9,0,0,6,11,8,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step123465 : Forces 13 101 11 [1,3,0,5,7,9,0,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step197122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197123⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197124⟩, step197125⟩, True.intro⟩, step197126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67509 : Forces 13 101 10 [1,3,0,5,7,9,0,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step123465
  decide +kernel

theorem step197127 : Forces 13 101 12 [1,3,0,5,7,0,9,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step197128 : Forces 13 101 12 [1,3,11,5,7,0,9,0,6,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step367044 : Forces 13 101 14 [1,3,0,5,7,11,9,0,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step367045 : Forces 13 101 14 [1,3,13,5,7,11,9,0,6,0,8,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step413139 : Forces 13 101 15 [1,3,0,5,7,11,9,13,6,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413140 : Forces 13 101 15 [1,3,14,5,7,11,9,13,6,0,8,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step413141 : Forces 13 101 15 [1,3,0,5,7,11,9,13,6,14,8,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step367046 : Forces 13 101 14 [1,3,0,5,7,11,9,13,6,0,8,2] [] Required := by
  refine splitGap ?_ step413139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367047 : Forces 13 101 14 [1,3,0,5,7,11,9,0,6,13,8,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step286549 : Forces 13 101 13 [1,3,0,5,7,11,9,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step367044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367045⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367046⟩, True.intro⟩, step367047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197129 : Forces 13 101 12 [1,3,0,5,7,11,9,0,6,0,8,2] [] Required := by
  refine advance 3 5 ?_ step286549
  decide +kernel

theorem step367048 : Forces 13 101 14 [1,3,0,5,7,0,9,11,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step367049 : Forces 13 101 14 [1,3,13,5,7,0,9,11,6,0,8,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step367050 : Forces 13 101 14 [1,3,0,5,7,13,9,11,6,0,8,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step367051 : Forces 13 101 14 [1,3,0,5,7,0,9,11,6,13,8,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step286550 : Forces 13 101 13 [1,3,0,5,7,0,9,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step367048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367049⟩, True.intro⟩, True.intro⟩, step367050⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197130 : Forces 13 101 12 [1,3,0,5,7,0,9,11,6,0,8,2] [] Required := by
  refine advance 3 5 ?_ step286550
  decide +kernel

theorem step367052 : Forces 13 101 14 [1,3,0,5,7,0,9,0,6,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step367053 : Forces 13 101 14 [1,3,13,5,7,0,9,0,6,11,8,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step367054 : Forces 13 101 14 [1,3,0,5,7,13,9,0,6,11,8,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step367055 : Forces 13 101 14 [1,3,0,5,7,0,9,13,6,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step286551 : Forces 13 101 13 [1,3,0,5,7,0,9,0,6,11,8,2] [] Required := by
  refine splitGap ?_ step367052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367053⟩, True.intro⟩, True.intro⟩, step367054⟩, True.intro⟩, step367055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197131 : Forces 13 101 12 [1,3,0,5,7,0,9,0,6,11,8,2] [] Required := by
  refine advance 3 5 ?_ step286551
  decide +kernel

theorem step123466 : Forces 13 101 11 [1,3,0,5,7,0,9,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step197127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197128⟩, True.intro⟩, True.intro⟩, step197129⟩, True.intro⟩, step197130⟩, True.intro⟩, step197131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67510 : Forces 13 101 10 [1,3,0,5,7,0,9,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step123466
  decide +kernel

theorem step197132 : Forces 13 101 12 [1,3,0,5,7,0,0,9,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step197133 : Forces 13 101 12 [1,3,11,5,7,0,0,9,6,0,8,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step367056 : Forces 13 101 14 [1,3,0,5,7,11,0,9,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step367057 : Forces 13 101 14 [1,3,13,5,7,11,0,9,6,0,8,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step413142 : Forces 13 101 15 [1,3,0,5,7,11,13,9,6,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413143 : Forces 13 101 15 [1,3,14,5,7,11,13,9,6,0,8,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step413144 : Forces 13 101 15 [1,3,0,5,7,11,13,9,6,14,8,2] [] Required := by
  refine collision 5 7 9 12 24 ?_
  decide +kernel

theorem step367058 : Forces 13 101 14 [1,3,0,5,7,11,13,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step413142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367059 : Forces 13 101 14 [1,3,0,5,7,11,0,9,6,13,8,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step286552 : Forces 13 101 13 [1,3,0,5,7,11,0,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step367056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367057⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367058⟩, True.intro⟩, True.intro⟩, step367059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197134 : Forces 13 101 12 [1,3,0,5,7,11,0,9,6,0,8,2] [] Required := by
  refine advance 3 5 ?_ step286552
  decide +kernel

theorem step367060 : Forces 13 101 14 [1,3,0,5,7,0,11,9,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step367061 : Forces 13 101 14 [1,3,13,5,7,0,11,9,6,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step367062 : Forces 13 101 14 [1,3,0,5,7,13,11,9,6,0,8,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step367063 : Forces 13 101 14 [1,3,0,5,7,0,11,9,6,13,8,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step286553 : Forces 13 101 13 [1,3,0,5,7,0,11,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step367060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367061⟩, True.intro⟩, True.intro⟩, step367062⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197135 : Forces 13 101 12 [1,3,0,5,7,0,11,9,6,0,8,2] [] Required := by
  refine advance 3 5 ?_ step286553
  decide +kernel

theorem step197136 : Forces 13 101 12 [1,3,0,5,7,0,0,9,6,11,8,2] [] Required := by
  refine priced 9999 [(833,p 0x154c831439882c518828c2),(278,p 0x1344731431882c518828c2),(833,p 0x318c)] ?_
  decide +kernel

theorem step123467 : Forces 13 101 11 [1,3,0,5,7,0,0,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step197132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197133⟩, True.intro⟩, True.intro⟩, step197134⟩, step197135⟩, True.intro⟩, True.intro⟩, step197136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67511 : Forces 13 101 10 [1,3,0,5,7,0,0,9,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step123467
  decide +kernel

theorem step197137 : Forces 13 101 12 [1,3,0,5,7,0,0,0,6,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x6534c831439882c518828c2),(1,p 0x4d3447314318824418820c2),(1,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step197138 : Forces 13 101 12 [1,3,11,5,7,0,0,0,6,9,8,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step197139 : Forces 13 101 12 [1,3,0,5,7,11,0,0,6,9,8,2] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step197140 : Forces 13 101 12 [1,3,0,5,7,0,11,0,6,9,8,2] [] Required := by
  refine priced 9 [(1,p 0x32520e44731439882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step197141 : Forces 13 101 12 [1,3,0,5,7,0,0,11,6,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step123468 : Forces 13 101 11 [1,3,0,5,7,0,0,0,6,9,8,2] [] Required := by
  refine splitGap ?_ step197137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197138⟩, True.intro⟩, True.intro⟩, step197139⟩, step197140⟩, step197141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67512 : Forces 13 101 10 [1,3,0,5,7,0,0,0,6,9,8,2] [] Required := by
  refine advance 10 12 ?_ step123468
  decide +kernel

theorem step31827 : Forces 13 101 9 [1,3,0,5,7,0,0,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step67507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67508⟩, True.intro⟩, True.intro⟩, step67509⟩, step67510⟩, step67511⟩, True.intro⟩, step67512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14365 : Forces 13 101 8 [1,3,0,5,7,0,0,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step31821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31822⟩, True.intro⟩, True.intro⟩, step31823⟩, step31824⟩, step31825⟩, True.intro⟩, step31826⟩, step31827⟩, True.intro⟩
  decide +kernel

end Pure13L101
