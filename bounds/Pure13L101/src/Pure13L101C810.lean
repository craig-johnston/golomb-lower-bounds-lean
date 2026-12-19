import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31925 : Forces 13 101 9 [1,3,0,6,5,0,0,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262926534c831439882c518828c2),(1,p 0xcb262924d3447314318824418820c2),(1,p 0x19314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step31926 : Forces 13 101 9 [1,3,8,6,5,0,0,0,7,0,0,2] [] Required := by
  refine collision 1 3 3 5 11 ?_
  decide +kernel

theorem step31927 : Forces 13 101 9 [1,3,0,6,5,8,0,0,7,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x659314932a92730839439c834618830c2),(834,p 0x19294a2239ce),(833,p 0x64a52839ce)] ?_
  decide +kernel

theorem step67815 : Forces 13 101 10 [1,3,0,6,5,0,8,0,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831439882c518828c2),(1,p 0x6593149264a0e447314318824418820c2),(1,p 0xc98a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step67816 : Forces 13 101 10 [1,3,9,6,5,0,8,0,7,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step67817 : Forces 13 101 10 [1,3,0,6,5,9,8,0,7,0,0,2] [] Required := by
  refine priced 10003 [(667,p 0x32c98a4992907128309414420834618830c2),(222,p 0xcb2629254941c420c2c518828c2),(1667,p 0x325294)] ?_
  decide +kernel

theorem step67818 : Forces 13 101 10 [1,3,0,6,5,0,8,9,7,0,0,2] [] Required := by
  refine priced 10002 [(124,p 0x32c98a48c520528e4c931449883c618830c2),(839,p 0x32c98a48c520528e4c831439882c518828c2),(93,p 0xcb252923c731431882c518828c2)] ?_
  decide +kernel

theorem step124056 : Forces 13 101 11 [1,3,0,6,5,0,8,0,7,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step124057 : Forces 13 101 11 [1,3,10,6,5,0,8,0,7,9,0,2] [] Required := by
  refine collision 2 4 8 10 16 ?_
  decide +kernel

theorem step124058 : Forces 13 101 11 [1,3,0,6,5,10,8,0,7,9,0,2] [] Required := by
  refine priced 10003 [(625,p 0x19316a18b4992907128308414420834518828c2),(417,p 0x64c5a862d254941c420c2c518828c2),(2500,p 0x5ad6)] ?_
  decide +kernel

theorem step124059 : Forces 13 101 11 [1,3,0,6,5,0,8,10,7,9,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step367567 : Forces 13 101 14 [1,3,0,6,5,0,8,0,7,9,10,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step367568 : Forces 13 101 14 [1,3,13,6,5,0,8,0,7,9,10,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step367569 : Forces 13 101 14 [1,3,0,6,5,13,8,0,7,9,10,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step367570 : Forces 13 101 14 [1,3,0,6,5,0,8,13,7,9,10,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step287627 : Forces 13 101 13 [1,3,0,6,5,0,8,0,7,9,10,2] [] Required := by
  refine splitGap ?_ step367567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367568⟩, True.intro⟩, True.intro⟩, step367569⟩, True.intro⟩, step367570⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198007 : Forces 13 101 12 [1,3,0,6,5,0,8,0,7,9,10,2] [] Required := by
  refine advance 10 12 ?_ step287627
  decide +kernel

theorem step124060 : Forces 13 101 11 [1,3,0,6,5,0,8,0,7,9,10,2] [] Required := by
  refine advance 3 5 ?_ step198007
  decide +kernel

theorem step67819 : Forces 13 101 10 [1,3,0,6,5,0,8,0,7,9,0,2] [] Required := by
  refine splitGap ?_ step124056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124057⟩, True.intro⟩, True.intro⟩, step124058⟩, True.intro⟩, step124059⟩, True.intro⟩, True.intro⟩, step124060⟩, True.intro⟩
  decide +kernel

theorem step67820 : Forces 13 101 10 [1,3,0,6,5,0,8,0,7,0,9,2] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step31928 : Forces 13 101 9 [1,3,0,6,5,0,8,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step67815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67816⟩, True.intro⟩, True.intro⟩, step67817⟩, True.intro⟩, step67818⟩, True.intro⟩, step67819⟩, step67820⟩, True.intro⟩
  decide +kernel

theorem step31929 : Forces 13 101 9 [1,3,0,6,5,0,0,8,7,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x659314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step67821 : Forces 13 101 10 [1,3,0,6,5,0,0,0,7,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d26534c831439882c518828c2),(1,p 0x64c5a862d24d3447314318824418820c2),(1,p 0x19316a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step67822 : Forces 13 101 10 [1,3,9,6,5,0,0,0,7,8,0,2] [] Required := by
  refine collision 2 4 8 10 15 ?_
  decide +kernel

theorem step67823 : Forces 13 101 10 [1,3,0,6,5,9,0,0,7,8,0,2] [] Required := by
  refine priced 9998 [(119,p 0x3262d4316932a92730939441c834618830c2),(357,p 0x3262d4316932a92730839439c834618830c2),(476,p 0x3262d431692a990730739439c82c518828c2),(1667,p 0x316b2239ce)] ?_
  decide +kernel

theorem step124061 : Forces 13 101 11 [1,3,0,6,5,0,9,0,7,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step124062 : Forces 13 101 11 [1,3,10,6,5,0,9,0,7,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step124063 : Forces 13 101 11 [1,3,0,6,5,10,9,0,7,8,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step124064 : Forces 13 101 11 [1,3,0,6,5,0,9,10,7,8,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step124065 : Forces 13 101 11 [1,3,0,6,5,0,9,0,7,8,10,2] [] Required := by
  refine priced 10000 [(556,p 0x32520e44831439882c518828c2),(555,p 0x2e520e44731439882c518828c2),(1667,p 0x318c)] ?_
  decide +kernel

theorem step67824 : Forces 13 101 10 [1,3,0,6,5,0,9,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step124061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124062⟩, True.intro⟩, True.intro⟩, step124063⟩, True.intro⟩, step124064⟩, True.intro⟩, True.intro⟩, step124065⟩, True.intro⟩
  decide +kernel

theorem step67825 : Forces 13 101 10 [1,3,0,6,5,0,0,9,7,8,0,2] [] Required := by
  refine priced 10000 [(741,p 0x3262d4316918b4154c831439882c518828c2),(370,p 0x3262d4316918b41544731431882c518828c2),(1111,p 0xb5ac318c)] ?_
  decide +kernel

theorem step67826 : Forces 13 101 10 [1,3,0,6,5,0,0,0,7,8,9,2] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step31930 : Forces 13 101 9 [1,3,0,6,5,0,0,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step67821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67822⟩, True.intro⟩, True.intro⟩, step67823⟩, step67824⟩, step67825⟩, True.intro⟩, True.intro⟩, step67826⟩, True.intro⟩
  decide +kernel

theorem step67827 : Forces 13 101 10 [1,3,0,6,5,0,0,0,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step67828 : Forces 13 101 10 [1,3,9,6,5,0,0,0,7,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step67829 : Forces 13 101 10 [1,3,0,6,5,9,0,0,7,0,8,2] [] Required := by
  refine priced 9997 [(476,p 0x19314932a92730839439c834618830c2),(476,p 0x1931492a990730739439c82c518828c2),(1905,p 0x294a2239ce)] ?_
  decide +kernel

theorem step287628 : Forces 13 101 13 [1,3,0,6,5,0,9,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step287629 : Forces 13 101 13 [1,3,12,6,5,0,9,0,7,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step367571 : Forces 13 101 14 [1,3,0,6,5,12,9,0,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step367572 : Forces 13 101 14 [1,3,13,6,5,12,9,0,7,0,8,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step413410 : Forces 13 101 15 [1,3,0,6,5,12,9,13,7,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413411 : Forces 13 101 15 [1,3,14,6,5,12,9,13,7,0,8,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step413412 : Forces 13 101 15 [1,3,0,6,5,12,9,13,7,14,8,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step367573 : Forces 13 101 14 [1,3,0,6,5,12,9,13,7,0,8,2] [] Required := by
  refine splitGap ?_ step413410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413411⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367574 : Forces 13 101 14 [1,3,0,6,5,12,9,0,7,13,8,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step287630 : Forces 13 101 13 [1,3,0,6,5,12,9,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step367571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367572⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367573⟩, True.intro⟩, step367574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367575 : Forces 13 101 14 [1,3,0,6,5,0,9,12,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step367576 : Forces 13 101 14 [1,3,13,6,5,0,9,12,7,0,8,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step413413 : Forces 13 101 15 [1,3,0,6,5,13,9,12,7,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413414 : Forces 13 101 15 [1,3,14,6,5,13,9,12,7,0,8,2] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step413415 : Forces 13 101 15 [1,3,0,6,5,13,9,12,7,14,8,2] [] Required := by
  refine collision 3 6 9 12 24 ?_
  decide +kernel

theorem step367577 : Forces 13 101 14 [1,3,0,6,5,13,9,12,7,0,8,2] [] Required := by
  refine splitGap ?_ step413413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367578 : Forces 13 101 14 [1,3,0,6,5,0,9,12,7,13,8,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step287631 : Forces 13 101 13 [1,3,0,6,5,0,9,12,7,0,8,2] [] Required := by
  refine splitGap ?_ step367575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367576⟩, True.intro⟩, True.intro⟩, step367577⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367579 : Forces 13 101 14 [1,3,0,6,5,0,9,0,7,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step367580 : Forces 13 101 14 [1,3,13,6,5,0,9,0,7,12,8,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step367581 : Forces 13 101 14 [1,3,0,6,5,13,9,0,7,12,8,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step367582 : Forces 13 101 14 [1,3,0,6,5,0,9,13,7,12,8,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step287632 : Forces 13 101 13 [1,3,0,6,5,0,9,0,7,12,8,2] [] Required := by
  refine splitGap ?_ step367579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367580⟩, True.intro⟩, True.intro⟩, step367581⟩, True.intro⟩, step367582⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198008 : Forces 13 101 12 [1,3,0,6,5,0,9,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step287628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287629⟩, True.intro⟩, True.intro⟩, step287630⟩, True.intro⟩, step287631⟩, True.intro⟩, step287632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124066 : Forces 13 101 11 [1,3,0,6,5,0,9,0,7,0,8,2] [] Required := by
  refine advance 3 5 ?_ step198008
  decide +kernel

theorem step67830 : Forces 13 101 10 [1,3,0,6,5,0,9,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124066
  decide +kernel

theorem step287633 : Forces 13 101 13 [1,3,0,6,5,0,0,9,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step287634 : Forces 13 101 13 [1,3,12,6,5,0,0,9,7,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step367583 : Forces 13 101 14 [1,3,0,6,5,12,0,9,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step367584 : Forces 13 101 14 [1,3,13,6,5,12,0,9,7,0,8,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step367585 : Forces 13 101 14 [1,3,0,6,5,12,13,9,7,0,8,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520528e34618830c2)] ?_
  decide +kernel

theorem step367586 : Forces 13 101 14 [1,3,0,6,5,12,0,9,7,13,8,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step287635 : Forces 13 101 13 [1,3,0,6,5,12,0,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step367583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367584⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367585⟩, True.intro⟩, True.intro⟩, step367586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367587 : Forces 13 101 14 [1,3,0,6,5,0,12,9,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step367588 : Forces 13 101 14 [1,3,13,6,5,0,12,9,7,0,8,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step413416 : Forces 13 101 15 [1,3,0,6,5,13,12,9,7,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413417 : Forces 13 101 15 [1,3,14,6,5,13,12,9,7,0,8,2] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step413418 : Forces 13 101 15 [1,3,0,6,5,13,12,9,7,14,8,2] [] Required := by
  refine collision 3 6 9 12 24 ?_
  decide +kernel

theorem step367589 : Forces 13 101 14 [1,3,0,6,5,13,12,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step413416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367590 : Forces 13 101 14 [1,3,0,6,5,0,12,9,7,13,8,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step287636 : Forces 13 101 13 [1,3,0,6,5,0,12,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step367587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367588⟩, True.intro⟩, True.intro⟩, step367589⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367591 : Forces 13 101 14 [1,3,0,6,5,0,0,9,7,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step367592 : Forces 13 101 14 [1,3,13,6,5,0,0,9,7,12,8,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step413419 : Forces 13 101 15 [1,3,0,6,5,13,0,9,7,12,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step413420 : Forces 13 101 15 [1,3,14,6,5,13,0,9,7,12,8,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step413421 : Forces 13 101 15 [1,3,0,6,5,13,14,9,7,12,8,2] [] Required := by
  refine collision 5 7 8 11 27 ?_
  decide +kernel

theorem step367593 : Forces 13 101 14 [1,3,0,6,5,13,0,9,7,12,8,2] [] Required := by
  refine splitGap ?_ step413419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413420⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367594 : Forces 13 101 14 [1,3,0,6,5,0,13,9,7,12,8,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step287637 : Forces 13 101 13 [1,3,0,6,5,0,0,9,7,12,8,2] [] Required := by
  refine splitGap ?_ step367591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367592⟩, True.intro⟩, True.intro⟩, step367593⟩, step367594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198009 : Forces 13 101 12 [1,3,0,6,5,0,0,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step287633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287634⟩, True.intro⟩, True.intro⟩, step287635⟩, step287636⟩, True.intro⟩, True.intro⟩, step287637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124067 : Forces 13 101 11 [1,3,0,6,5,0,0,9,7,0,8,2] [] Required := by
  refine advance 3 5 ?_ step198009
  decide +kernel

theorem step67831 : Forces 13 101 10 [1,3,0,6,5,0,0,9,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124067
  decide +kernel

theorem step67832 : Forces 13 101 10 [1,3,0,6,5,0,0,0,7,9,8,2] [] Required := by
  refine priced 9 [(1,p 0x65344731439882c518828c2),(1,p 0x89e318c),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step31931 : Forces 13 101 9 [1,3,0,6,5,0,0,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step67827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67828⟩, True.intro⟩, True.intro⟩, step67829⟩, step67830⟩, step67831⟩, True.intro⟩, step67832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14392 : Forces 13 101 8 [1,3,0,6,5,0,0,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step31925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31926⟩, True.intro⟩, True.intro⟩, step31927⟩, step31928⟩, step31929⟩, True.intro⟩, step31930⟩, step31931⟩, True.intro⟩
  decide +kernel

theorem step31932 : Forces 13 101 9 [1,3,0,6,5,0,0,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5196534c831439882c518828c2),(1,p 0xc98b5194d3447314318824418820c2),(1,p 0x64c5a89a689e318a1c318818c2)] ?_
  decide +kernel

theorem step31933 : Forces 13 101 9 [1,3,8,6,5,0,0,0,0,7,0,2] [] Required := by
  refine collision 1 3 3 5 11 ?_
  decide +kernel

theorem step31934 : Forces 13 101 9 [1,3,0,6,5,8,0,0,0,7,0,2] [] Required := by
  refine priced 10002 [(455,p 0x64c5a8cb2a92730839441c834618830c2),(454,p 0x64c5a8caa990730739439c834518828c2),(1818,p 0xc5ac9a239ce)] ?_
  decide +kernel

theorem step67833 : Forces 13 101 10 [1,3,0,6,5,0,8,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step67834 : Forces 13 101 10 [1,3,9,6,5,0,8,0,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step67835 : Forces 13 101 10 [1,3,0,6,5,9,8,0,0,7,0,2] [] Required := by
  refine priced 5001 [(52,p 0x3262d4659310714830a4144a083c718838c2),(469,p 0x19316a32a928388418420a2c518828c2),(781,p 0x316b264210),(52,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step67836 : Forces 13 101 10 [1,3,0,6,5,0,8,9,0,7,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step124068 : Forces 13 101 11 [1,3,0,6,5,0,8,0,9,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step124069 : Forces 13 101 11 [1,3,10,6,5,0,8,0,9,7,0,2] [] Required := by
  refine collision 2 4 8 10 16 ?_
  decide +kernel

theorem step124070 : Forces 13 101 11 [1,3,0,6,5,10,8,0,9,7,0,2] [] Required := by
  refine priced 10003 [(625,p 0x19316a18b4992907128308414420834518828c2),(417,p 0x64c5a862d254941c420c2c518828c2),(2500,p 0x5ad6)] ?_
  decide +kernel

theorem step124071 : Forces 13 101 11 [1,3,0,6,5,0,8,10,9,7,0,2] [] Required := by
  refine priced 100 [(1,p 0xc98b50c5a462d04c831441883c718828c2),(8,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d244831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step367595 : Forces 13 101 14 [1,3,0,6,5,0,8,0,9,7,10,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step367596 : Forces 13 101 14 [1,3,13,6,5,0,8,0,9,7,10,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step367597 : Forces 13 101 14 [1,3,0,6,5,13,8,0,9,7,10,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step367598 : Forces 13 101 14 [1,3,0,6,5,0,8,13,9,7,10,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step287638 : Forces 13 101 13 [1,3,0,6,5,0,8,0,9,7,10,2] [] Required := by
  refine splitGap ?_ step367595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367596⟩, True.intro⟩, True.intro⟩, step367597⟩, True.intro⟩, step367598⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198010 : Forces 13 101 12 [1,3,0,6,5,0,8,0,9,7,10,2] [] Required := by
  refine advance 10 12 ?_ step287638
  decide +kernel

theorem step124072 : Forces 13 101 11 [1,3,0,6,5,0,8,0,9,7,10,2] [] Required := by
  refine advance 3 5 ?_ step198010
  decide +kernel

theorem step67837 : Forces 13 101 10 [1,3,0,6,5,0,8,0,9,7,0,2] [] Required := by
  refine splitGap ?_ step124068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124069⟩, True.intro⟩, True.intro⟩, step124070⟩, True.intro⟩, step124071⟩, True.intro⟩, True.intro⟩, step124072⟩, True.intro⟩
  decide +kernel

theorem step67838 : Forces 13 101 10 [1,3,0,6,5,0,8,0,0,7,9,2] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step31935 : Forces 13 101 9 [1,3,0,6,5,0,8,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step67833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67834⟩, True.intro⟩, True.intro⟩, step67835⟩, True.intro⟩, step67836⟩, step67837⟩, True.intro⟩, step67838⟩, True.intro⟩
  decide +kernel

theorem step67839 : Forces 13 101 10 [1,3,0,6,5,0,0,8,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step67840 : Forces 13 101 10 [1,3,9,6,5,0,0,8,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step67841 : Forces 13 101 10 [1,3,0,6,5,9,0,8,0,7,0,2] [] Required := by
  refine priced 33 [(2,p 0x3262d464c4a0a92730839441c834618830c2),(1,p 0x3262d464c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step67842 : Forces 13 101 10 [1,3,0,6,5,0,9,8,0,7,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step67843 : Forces 13 101 10 [1,3,0,6,5,0,0,8,9,7,0,2] [] Required := by
  refine priced 10000 [(741,p 0x3262d4316918b4154c831439882c518828c2),(370,p 0x3262d4316918b41544731431882c518828c2),(1111,p 0xb5ac318c)] ?_
  decide +kernel

theorem step67844 : Forces 13 101 10 [1,3,0,6,5,0,0,8,0,7,9,2] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step31936 : Forces 13 101 9 [1,3,0,6,5,0,0,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step67839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67840⟩, True.intro⟩, True.intro⟩, step67841⟩, step67842⟩, True.intro⟩, step67843⟩, True.intro⟩, step67844⟩, True.intro⟩
  decide +kernel

theorem step67845 : Forces 13 101 10 [1,3,0,6,5,0,0,0,8,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d26534c831439882c518828c2),(1,p 0x64c5a862d24d3447314318824418820c2),(1,p 0x19316a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step67846 : Forces 13 101 10 [1,3,9,6,5,0,0,0,8,7,0,2] [] Required := by
  refine collision 2 4 8 10 15 ?_
  decide +kernel

theorem step67847 : Forces 13 101 10 [1,3,0,6,5,9,0,0,8,7,0,2] [] Required := by
  refine priced 9998 [(119,p 0x3262d4316932a92730939441c834618830c2),(357,p 0x3262d4316932a92730839439c834618830c2),(476,p 0x3262d431692a990730739439c82c518828c2),(1667,p 0x316b2239ce)] ?_
  decide +kernel

theorem step124073 : Forces 13 101 11 [1,3,0,6,5,0,9,0,8,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step124074 : Forces 13 101 11 [1,3,10,6,5,0,9,0,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step124075 : Forces 13 101 11 [1,3,0,6,5,10,9,0,8,7,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step124076 : Forces 13 101 11 [1,3,0,6,5,0,9,10,8,7,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step124077 : Forces 13 101 11 [1,3,0,6,5,0,9,0,8,7,10,2] [] Required := by
  refine priced 10000 [(556,p 0x32520e44831439882c518828c2),(555,p 0x2e520e44731439882c518828c2),(1667,p 0x318c)] ?_
  decide +kernel

theorem step67848 : Forces 13 101 10 [1,3,0,6,5,0,9,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step124073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124074⟩, True.intro⟩, True.intro⟩, step124075⟩, True.intro⟩, step124076⟩, True.intro⟩, True.intro⟩, step124077⟩, True.intro⟩
  decide +kernel

theorem step67849 : Forces 13 101 10 [1,3,0,6,5,0,0,9,8,7,0,2] [] Required := by
  refine priced 10000 [(741,p 0x3262d4316918b4154c831439882c518828c2),(370,p 0x3262d4316918b41544731431882c518828c2),(1111,p 0xb5ac318c)] ?_
  decide +kernel

theorem step67850 : Forces 13 101 10 [1,3,0,6,5,0,0,0,8,7,9,2] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step31937 : Forces 13 101 9 [1,3,0,6,5,0,0,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step67845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67846⟩, True.intro⟩, True.intro⟩, step67847⟩, step67848⟩, step67849⟩, True.intro⟩, True.intro⟩, step67850⟩, True.intro⟩
  decide +kernel

theorem step67851 : Forces 13 101 10 [1,3,0,6,5,0,0,0,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x196534c831439882c518828c2),(1,p 0x194d3447314318824418820c2),(1,p 0x9a689e318a1c318818c2)] ?_
  decide +kernel

theorem step67852 : Forces 13 101 10 [1,3,9,6,5,0,0,0,0,7,8,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step67853 : Forces 13 101 10 [1,3,0,6,5,9,0,0,0,7,8,2] [] Required := by
  refine priced 9 [(1,p 0xcaa890730739439c82c518828c2),(3,p 0x9a239ce)] ?_
  decide +kernel

theorem step287639 : Forces 13 101 13 [1,3,0,6,5,0,9,0,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step287640 : Forces 13 101 13 [1,3,12,6,5,0,9,0,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step287641 : Forces 13 101 13 [1,3,0,6,5,12,9,0,0,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step367599 : Forces 13 101 14 [1,3,0,6,5,0,9,12,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step367600 : Forces 13 101 14 [1,3,13,6,5,0,9,12,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step413422 : Forces 13 101 15 [1,3,0,6,5,13,9,12,0,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413423 : Forces 13 101 15 [1,3,14,6,5,13,9,12,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413424 : Forces 13 101 15 [1,3,0,6,5,13,9,12,14,7,8,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step367601 : Forces 13 101 14 [1,3,0,6,5,13,9,12,0,7,8,2] [] Required := by
  refine splitGap ?_ step413422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413424⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413425 : Forces 13 101 15 [1,3,0,6,5,0,9,12,13,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413426 : Forces 13 101 15 [1,3,14,6,5,0,9,12,13,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413427 : Forces 13 101 15 [1,3,0,6,5,14,9,12,13,7,8,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step367602 : Forces 13 101 14 [1,3,0,6,5,0,9,12,13,7,8,2] [] Required := by
  refine splitGap ?_ step413425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413426⟩, True.intro⟩, True.intro⟩, step413427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287642 : Forces 13 101 13 [1,3,0,6,5,0,9,12,0,7,8,2] [] Required := by
  refine splitGap ?_ step367599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367600⟩, True.intro⟩, True.intro⟩, step367601⟩, True.intro⟩, True.intro⟩, step367602⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367603 : Forces 13 101 14 [1,3,0,6,5,0,9,0,12,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step367604 : Forces 13 101 14 [1,3,13,6,5,0,9,0,12,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step367605 : Forces 13 101 14 [1,3,0,6,5,13,9,0,12,7,8,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step413428 : Forces 13 101 15 [1,3,0,6,5,0,9,13,12,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413429 : Forces 13 101 15 [1,3,14,6,5,0,9,13,12,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413430 : Forces 13 101 15 [1,3,0,6,5,14,9,13,12,7,8,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step367606 : Forces 13 101 14 [1,3,0,6,5,0,9,13,12,7,8,2] [] Required := by
  refine splitGap ?_ step413428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413429⟩, True.intro⟩, True.intro⟩, step413430⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287643 : Forces 13 101 13 [1,3,0,6,5,0,9,0,12,7,8,2] [] Required := by
  refine splitGap ?_ step367603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367604⟩, True.intro⟩, True.intro⟩, step367605⟩, True.intro⟩, step367606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198011 : Forces 13 101 12 [1,3,0,6,5,0,9,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step287639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287640⟩, True.intro⟩, True.intro⟩, step287641⟩, True.intro⟩, step287642⟩, step287643⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124078 : Forces 13 101 11 [1,3,0,6,5,0,9,0,0,7,8,2] [] Required := by
  refine advance 3 5 ?_ step198011
  decide +kernel

theorem step67854 : Forces 13 101 10 [1,3,0,6,5,0,9,0,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step124078
  decide +kernel

theorem step287644 : Forces 13 101 13 [1,3,0,6,5,0,0,9,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step287645 : Forces 13 101 13 [1,3,12,6,5,0,0,9,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step287646 : Forces 13 101 13 [1,3,0,6,5,12,0,9,0,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step367607 : Forces 13 101 14 [1,3,0,6,5,0,12,9,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step367608 : Forces 13 101 14 [1,3,13,6,5,0,12,9,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step413431 : Forces 13 101 15 [1,3,0,6,5,13,12,9,0,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413432 : Forces 13 101 15 [1,3,14,6,5,13,12,9,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413433 : Forces 13 101 15 [1,3,0,6,5,13,12,9,14,7,8,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step367609 : Forces 13 101 14 [1,3,0,6,5,13,12,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step413431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413434 : Forces 13 101 15 [1,3,0,6,5,0,12,9,13,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413435 : Forces 13 101 15 [1,3,14,6,5,0,12,9,13,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413436 : Forces 13 101 15 [1,3,0,6,5,14,12,9,13,7,8,2] [] Required := by
  refine collision 3 7 7 11 37 ?_
  decide +kernel

theorem step367610 : Forces 13 101 14 [1,3,0,6,5,0,12,9,13,7,8,2] [] Required := by
  refine splitGap ?_ step413434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413435⟩, True.intro⟩, True.intro⟩, step413436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287647 : Forces 13 101 13 [1,3,0,6,5,0,12,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step367607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367608⟩, True.intro⟩, True.intro⟩, step367609⟩, True.intro⟩, True.intro⟩, step367610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367611 : Forces 13 101 14 [1,3,0,6,5,0,0,9,12,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step367612 : Forces 13 101 14 [1,3,13,6,5,0,0,9,12,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step413437 : Forces 13 101 15 [1,3,0,6,5,13,0,9,12,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step413438 : Forces 13 101 15 [1,3,14,6,5,13,0,9,12,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413439 : Forces 13 101 15 [1,3,0,6,5,13,14,9,12,7,8,2] [] Required := by
  refine collision 5 7 8 11 27 ?_
  decide +kernel

theorem step367613 : Forces 13 101 14 [1,3,0,6,5,13,0,9,12,7,8,2] [] Required := by
  refine splitGap ?_ step413437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413438⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413439⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367614 : Forces 13 101 14 [1,3,0,6,5,0,13,9,12,7,8,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step287648 : Forces 13 101 13 [1,3,0,6,5,0,0,9,12,7,8,2] [] Required := by
  refine splitGap ?_ step367611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367612⟩, True.intro⟩, True.intro⟩, step367613⟩, step367614⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198012 : Forces 13 101 12 [1,3,0,6,5,0,0,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step287644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287645⟩, True.intro⟩, True.intro⟩, step287646⟩, step287647⟩, True.intro⟩, step287648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124079 : Forces 13 101 11 [1,3,0,6,5,0,0,9,0,7,8,2] [] Required := by
  refine advance 3 5 ?_ step198012
  decide +kernel

theorem step67855 : Forces 13 101 10 [1,3,0,6,5,0,0,9,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step124079
  decide +kernel

theorem step67856 : Forces 13 101 10 [1,3,0,6,5,0,0,0,9,7,8,2] [] Required := by
  refine priced 9 [(1,p 0x65344731439882c518828c2),(1,p 0x89e318c),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step31938 : Forces 13 101 9 [1,3,0,6,5,0,0,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step67851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67852⟩, True.intro⟩, True.intro⟩, step67853⟩, step67854⟩, step67855⟩, step67856⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14393 : Forces 13 101 8 [1,3,0,6,5,0,0,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step31932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31933⟩, True.intro⟩, True.intro⟩, step31934⟩, step31935⟩, step31936⟩, step31937⟩, True.intro⟩, step31938⟩, True.intro⟩
  decide +kernel

end Pure13L101
