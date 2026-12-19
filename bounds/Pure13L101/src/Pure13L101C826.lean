import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32100 : Forces 13 101 9 [1,3,0,0,5,0,7,0,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step68291 : Forces 13 101 10 [1,3,8,0,5,0,7,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step68292 : Forces 13 101 10 [1,3,8,9,5,0,7,0,6,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step124667 : Forces 13 101 11 [1,3,8,0,5,9,7,0,6,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98a499250712830841478a41852082902),(1,p 0x1964c524992838841868841842082102),(1,p 0x3262944c841c2908)] ?_
  decide +kernel

theorem step124668 : Forces 13 101 11 [1,3,8,10,5,9,7,0,6,0,0,2] [] Required := by
  refine collision 1 4 4 7 21 ?_
  decide +kernel

theorem step124669 : Forces 13 101 11 [1,3,8,0,5,9,7,10,6,0,0,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step124670 : Forces 13 101 11 [1,3,8,0,5,9,7,0,6,10,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step124671 : Forces 13 101 11 [1,3,8,0,5,9,7,0,6,0,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step68293 : Forces 13 101 10 [1,3,8,0,5,9,7,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step124667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124668⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124669⟩, True.intro⟩, step124670⟩, step124671⟩, True.intro⟩
  decide +kernel

theorem step124672 : Forces 13 101 11 [1,3,8,0,5,0,7,9,6,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c52462904c831478a41852082902),(1,p 0xcb2629244731468841842082102),(1,p 0x3262943c63142908)] ?_
  decide +kernel

theorem step124673 : Forces 13 101 11 [1,3,8,10,5,0,7,9,6,0,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step124674 : Forces 13 101 11 [1,3,8,0,5,10,7,9,6,0,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step124675 : Forces 13 101 11 [1,3,8,0,5,0,7,9,6,10,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step124676 : Forces 13 101 11 [1,3,8,0,5,0,7,9,6,0,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step68294 : Forces 13 101 10 [1,3,8,0,5,0,7,9,6,0,0,2] [] Required := by
  refine splitGap ?_ step124672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124673⟩, True.intro⟩, step124674⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124675⟩, step124676⟩, True.intro⟩
  decide +kernel

theorem step124677 : Forces 13 101 11 [1,3,8,0,5,0,7,0,6,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step124678 : Forces 13 101 11 [1,3,8,10,5,0,7,0,6,9,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step124679 : Forces 13 101 11 [1,3,8,0,5,10,7,0,6,9,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step124680 : Forces 13 101 11 [1,3,8,0,5,0,7,10,6,9,0,2] [] Required := by
  refine priced 20 [(2,p 0xc98b50c5a462d04c831468a41852082902),(1,p 0x3262d43c73142908)] ?_
  decide +kernel

theorem step124681 : Forces 13 101 11 [1,3,8,0,5,0,7,0,6,9,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step68295 : Forces 13 101 10 [1,3,8,0,5,0,7,0,6,9,0,2] [] Required := by
  refine splitGap ?_ step124677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124678⟩, True.intro⟩, step124679⟩, True.intro⟩, step124680⟩, True.intro⟩, True.intro⟩, step124681⟩, True.intro⟩
  decide +kernel

theorem step68296 : Forces 13 101 10 [1,3,8,0,5,0,7,0,6,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step32101 : Forces 13 101 9 [1,3,8,0,5,0,7,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step68291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68292⟩, True.intro⟩, step68293⟩, True.intro⟩, step68294⟩, True.intro⟩, step68295⟩, step68296⟩, True.intro⟩
  decide +kernel

theorem step68297 : Forces 13 101 10 [1,3,0,8,5,0,7,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831439882c518828c2),(1,p 0x6593149264a0e447314318824418820c2),(1,p 0xc98a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step68298 : Forces 13 101 10 [1,3,9,8,5,0,7,0,6,0,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step124682 : Forces 13 101 11 [1,3,0,8,5,9,7,0,6,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a2c518828c2),(1,p 0xcb262924c941c420c24418820c2),(1,p 0x19314a26420e1c318818c2)] ?_
  decide +kernel

theorem step124683 : Forces 13 101 11 [1,3,10,8,5,9,7,0,6,0,0,2] [] Required := by
  refine collision 1 4 4 7 21 ?_
  decide +kernel

theorem step124684 : Forces 13 101 11 [1,3,0,8,5,9,7,10,6,0,0,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step124685 : Forces 13 101 11 [1,3,0,8,5,9,7,0,6,10,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step198547 : Forces 13 101 12 [1,3,0,8,5,9,7,0,6,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step198548 : Forces 13 101 12 [1,3,11,8,5,9,7,0,6,0,10,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step198549 : Forces 13 101 12 [1,3,0,8,5,9,7,11,6,0,10,2] [] Required := by
  refine priced 9997 [(588,p 0xc98a48c520528e34618830c2),(294,p 0xc98a48c520528e34518828c2),(1177,p 0x5294)] ?_
  decide +kernel

theorem step198550 : Forces 13 101 12 [1,3,0,8,5,9,7,0,6,11,10,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step124686 : Forces 13 101 11 [1,3,0,8,5,9,7,0,6,0,10,2] [] Required := by
  refine splitGap ?_ step198547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198549⟩, True.intro⟩, step198550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68299 : Forces 13 101 10 [1,3,0,8,5,9,7,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step124682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124683⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124684⟩, True.intro⟩, step124685⟩, step124686⟩, True.intro⟩
  decide +kernel

theorem step68300 : Forces 13 101 10 [1,3,0,8,5,0,7,9,6,0,0,2] [] Required := by
  refine priced 10002 [(124,p 0x32c98a48c520528e4c931449883c618830c2),(839,p 0x32c98a48c520528e4c831439882c518828c2),(93,p 0xcb252923c731431882c518828c2)] ?_
  decide +kernel

theorem step124687 : Forces 13 101 11 [1,3,0,8,5,0,7,0,6,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step124688 : Forces 13 101 11 [1,3,10,8,5,0,7,0,6,9,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step124689 : Forces 13 101 11 [1,3,0,8,5,10,7,0,6,9,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step124690 : Forces 13 101 11 [1,3,0,8,5,0,7,10,6,9,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step198551 : Forces 13 101 12 [1,3,0,8,5,0,7,0,6,9,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step198552 : Forces 13 101 12 [1,3,11,8,5,0,7,0,6,9,10,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step413744 : Forces 13 101 15 [1,3,0,8,5,11,7,0,6,9,10,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step413745 : Forces 13 101 15 [1,3,14,8,5,11,7,0,6,9,10,2] [] Required := by
  refine collision 2 5 8 12 27 ?_
  decide +kernel

theorem step413746 : Forces 13 101 15 [1,3,0,8,5,11,7,14,6,9,10,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step368227 : Forces 13 101 14 [1,3,0,8,5,11,7,0,6,9,10,2] [] Required := by
  refine splitGap ?_ step413744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413746⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288390 : Forces 13 101 13 [1,3,0,8,5,11,7,0,6,9,10,2] [] Required := by
  refine advance 3 5 ?_ step368227
  decide +kernel

theorem step198553 : Forces 13 101 12 [1,3,0,8,5,11,7,0,6,9,10,2] [] Required := by
  refine advance 10 12 ?_ step288390
  decide +kernel

theorem step198554 : Forces 13 101 12 [1,3,0,8,5,0,7,11,6,9,10,2] [] Required := by
  refine priced 9999 [(476,p 0x4c931439882c518828c2),(476,p 0x4c831431882c518828c2),(477,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step124691 : Forces 13 101 11 [1,3,0,8,5,0,7,0,6,9,10,2] [] Required := by
  refine splitGap ?_ step198551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198552⟩, True.intro⟩, True.intro⟩, step198553⟩, True.intro⟩, step198554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68301 : Forces 13 101 10 [1,3,0,8,5,0,7,0,6,9,0,2] [] Required := by
  refine splitGap ?_ step124687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124688⟩, True.intro⟩, True.intro⟩, step124689⟩, True.intro⟩, step124690⟩, True.intro⟩, True.intro⟩, step124691⟩, True.intro⟩
  decide +kernel

theorem step124692 : Forces 13 101 11 [1,3,0,8,5,0,7,0,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step124693 : Forces 13 101 11 [1,3,10,8,5,0,7,0,6,0,9,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step288391 : Forces 13 101 13 [1,3,0,8,5,10,7,0,6,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step288392 : Forces 13 101 13 [1,3,12,8,5,10,7,0,6,0,9,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step288393 : Forces 13 101 13 [1,3,0,8,5,10,7,12,6,0,9,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520528e34618830c2),(454,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step288394 : Forces 13 101 13 [1,3,0,8,5,10,7,0,6,12,9,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step198555 : Forces 13 101 12 [1,3,0,8,5,10,7,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step288391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288393⟩, True.intro⟩, step288394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124694 : Forces 13 101 11 [1,3,0,8,5,10,7,0,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step198555
  decide +kernel

theorem step124695 : Forces 13 101 11 [1,3,0,8,5,0,7,10,6,0,9,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step288395 : Forces 13 101 13 [1,3,0,8,5,0,7,0,6,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step288396 : Forces 13 101 13 [1,3,12,8,5,0,7,0,6,10,9,2] [] Required := by
  refine collision 2 5 8 11 25 ?_
  decide +kernel

theorem step288397 : Forces 13 101 13 [1,3,0,8,5,12,7,0,6,10,9,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step288398 : Forces 13 101 13 [1,3,0,8,5,0,7,12,6,10,9,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step198556 : Forces 13 101 12 [1,3,0,8,5,0,7,0,6,10,9,2] [] Required := by
  refine splitGap ?_ step288395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288396⟩, True.intro⟩, True.intro⟩, step288397⟩, True.intro⟩, step288398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124696 : Forces 13 101 11 [1,3,0,8,5,0,7,0,6,10,9,2] [] Required := by
  refine advance 10 12 ?_ step198556
  decide +kernel

theorem step68302 : Forces 13 101 10 [1,3,0,8,5,0,7,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step124692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124693⟩, True.intro⟩, True.intro⟩, step124694⟩, True.intro⟩, step124695⟩, True.intro⟩, step124696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32102 : Forces 13 101 9 [1,3,0,8,5,0,7,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step68297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68298⟩, True.intro⟩, True.intro⟩, step68299⟩, True.intro⟩, step68300⟩, True.intro⟩, step68301⟩, step68302⟩, True.intro⟩
  decide +kernel

theorem step68303 : Forces 13 101 10 [1,3,0,0,5,8,7,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step68304 : Forces 13 101 10 [1,3,9,0,5,8,7,0,6,0,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step124697 : Forces 13 101 11 [1,3,0,9,5,8,7,0,6,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a2c518828c2),(1,p 0xcb262924c941c420c24418820c2),(1,p 0x19314a26420e1c318818c2)] ?_
  decide +kernel

theorem step124698 : Forces 13 101 11 [1,3,10,9,5,8,7,0,6,0,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step124699 : Forces 13 101 11 [1,3,0,9,5,8,7,10,6,0,0,2] [] Required := by
  refine priced 10002 [(247,p 0x32c98a48c520628e34618830c2),(123,p 0x1964c524629034618830c2),(247,p 0x1964c524629034518828c2),(618,p 0xcb262922c318818c2)] ?_
  decide +kernel

theorem step124700 : Forces 13 101 11 [1,3,0,9,5,8,7,0,6,10,0,2] [] Required := by
  refine priced 10000 [(222,p 0x19316a18b499310714830a4144a083c718838c2),(667,p 0xc98b50c5a4a948389418420a34518828c2)] ?_
  decide +kernel

theorem step198557 : Forces 13 101 12 [1,3,0,9,5,8,7,0,6,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step198558 : Forces 13 101 12 [1,3,11,9,5,8,7,0,6,0,10,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step198559 : Forces 13 101 12 [1,3,0,9,5,8,7,11,6,0,10,2] [] Required := by
  refine priced 9997 [(588,p 0xc98a48c520528e34618830c2),(294,p 0xc98a48c520528e34518828c2),(1177,p 0x5294)] ?_
  decide +kernel

theorem step198560 : Forces 13 101 12 [1,3,0,9,5,8,7,0,6,11,10,2] [] Required := by
  refine collision 3 7 8 12 29 ?_
  decide +kernel

theorem step124701 : Forces 13 101 11 [1,3,0,9,5,8,7,0,6,0,10,2] [] Required := by
  refine splitGap ?_ step198557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198558⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198559⟩, True.intro⟩, step198560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68305 : Forces 13 101 10 [1,3,0,9,5,8,7,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step124697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124699⟩, True.intro⟩, step124700⟩, step124701⟩, True.intro⟩
  decide +kernel

theorem step68306 : Forces 13 101 10 [1,3,0,0,5,8,7,9,6,0,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step68307 : Forces 13 101 10 [1,3,0,0,5,8,7,0,6,9,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step124702 : Forces 13 101 11 [1,3,0,0,5,8,7,0,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step124703 : Forces 13 101 11 [1,3,10,0,5,8,7,0,6,0,9,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step124704 : Forces 13 101 11 [1,3,0,10,5,8,7,0,6,0,9,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step288399 : Forces 13 101 13 [1,3,0,0,5,8,7,10,6,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step288400 : Forces 13 101 13 [1,3,12,0,5,8,7,10,6,0,9,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step288401 : Forces 13 101 13 [1,3,0,12,5,8,7,10,6,0,9,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step288402 : Forces 13 101 13 [1,3,0,0,5,8,7,10,6,12,9,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step198561 : Forces 13 101 12 [1,3,0,0,5,8,7,10,6,0,9,2] [] Required := by
  refine splitGap ?_ step288399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288400⟩, step288401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124705 : Forces 13 101 11 [1,3,0,0,5,8,7,10,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step198561
  decide +kernel

theorem step288403 : Forces 13 101 13 [1,3,0,0,5,8,7,0,6,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step288404 : Forces 13 101 13 [1,3,12,0,5,8,7,0,6,10,9,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step288405 : Forces 13 101 13 [1,3,0,12,5,8,7,0,6,10,9,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step288406 : Forces 13 101 13 [1,3,0,0,5,8,7,12,6,10,9,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step198562 : Forces 13 101 12 [1,3,0,0,5,8,7,0,6,10,9,2] [] Required := by
  refine splitGap ?_ step288403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288404⟩, step288405⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124706 : Forces 13 101 11 [1,3,0,0,5,8,7,0,6,10,9,2] [] Required := by
  refine advance 10 12 ?_ step198562
  decide +kernel

theorem step68308 : Forces 13 101 10 [1,3,0,0,5,8,7,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step124702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124703⟩, step124704⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124705⟩, True.intro⟩, step124706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32103 : Forces 13 101 9 [1,3,0,0,5,8,7,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step68303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68304⟩, step68305⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68306⟩, True.intro⟩, step68307⟩, step68308⟩, True.intro⟩
  decide +kernel

theorem step68309 : Forces 13 101 10 [1,3,0,0,5,0,7,8,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98a48c520990628f2c518828c2),(1,p 0x1964c52488e628d24418820c2),(1,p 0x64c52878c628b1c318818c2)] ?_
  decide +kernel

theorem step68310 : Forces 13 101 10 [1,3,9,0,5,0,7,8,6,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x32c98a48c520528e4c931478a41852082902),(1667,p 0xc94a5063182108)] ?_
  decide +kernel

theorem step68311 : Forces 13 101 10 [1,3,0,9,5,0,7,8,6,0,0,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step68312 : Forces 13 101 10 [1,3,0,0,5,9,7,8,6,0,0,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step68313 : Forces 13 101 10 [1,3,0,0,5,0,7,8,6,9,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step124707 : Forces 13 101 11 [1,3,0,0,5,0,7,8,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step124708 : Forces 13 101 11 [1,3,10,0,5,0,7,8,6,0,9,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step124709 : Forces 13 101 11 [1,3,0,10,5,0,7,8,6,0,9,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step124710 : Forces 13 101 11 [1,3,0,0,5,10,7,8,6,0,9,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step124711 : Forces 13 101 11 [1,3,0,0,5,0,7,8,6,10,9,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step68314 : Forces 13 101 10 [1,3,0,0,5,0,7,8,6,0,9,2] [] Required := by
  refine splitGap ?_ step124707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124708⟩, step124709⟩, True.intro⟩, step124710⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32104 : Forces 13 101 9 [1,3,0,0,5,0,7,8,6,0,0,2] [] Required := by
  refine splitGap ?_ step68309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68310⟩, step68311⟩, True.intro⟩, step68312⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68313⟩, step68314⟩, True.intro⟩
  decide +kernel

theorem step68315 : Forces 13 101 10 [1,3,0,0,5,0,7,0,6,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step124712 : Forces 13 101 11 [1,3,9,0,5,0,7,0,6,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step124713 : Forces 13 101 11 [1,3,9,10,5,0,7,0,6,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step198563 : Forces 13 101 12 [1,3,9,0,5,10,7,0,6,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step198564 : Forces 13 101 12 [1,3,9,11,5,10,7,0,6,8,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a),(1,p 0x64c5a862d24c941c420c),(1,p 0x19316a26420e)] ?_
  decide +kernel

theorem step198565 : Forces 13 101 12 [1,3,9,0,5,10,7,11,6,8,0,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step198566 : Forces 13 101 12 [1,3,9,0,5,10,7,0,6,8,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step124714 : Forces 13 101 11 [1,3,9,0,5,10,7,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step198563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step198564⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198565⟩, True.intro⟩, True.intro⟩, step198566⟩, True.intro⟩
  decide +kernel

theorem step124715 : Forces 13 101 11 [1,3,9,0,5,0,7,10,6,8,0,2] [] Required := by
  refine priced 20 [(2,p 0xc98b50c5a462d04c831468a41852082902),(1,p 0x3262d43c73142908)] ?_
  decide +kernel

theorem step124716 : Forces 13 101 11 [1,3,9,0,5,0,7,0,6,8,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step68316 : Forces 13 101 10 [1,3,9,0,5,0,7,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step124712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124713⟩, True.intro⟩, step124714⟩, True.intro⟩, step124715⟩, True.intro⟩, True.intro⟩, step124716⟩, True.intro⟩
  decide +kernel

theorem step68317 : Forces 13 101 10 [1,3,0,9,5,0,7,0,6,8,0,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step68318 : Forces 13 101 10 [1,3,0,0,5,9,7,0,6,8,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step68319 : Forces 13 101 10 [1,3,0,0,5,0,7,9,6,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step124717 : Forces 13 101 11 [1,3,0,0,5,0,7,0,6,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step124718 : Forces 13 101 11 [1,3,10,0,5,0,7,0,6,8,9,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step288407 : Forces 13 101 13 [1,3,0,10,5,0,7,0,6,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step288408 : Forces 13 101 13 [1,3,12,10,5,0,7,0,6,8,9,2] [] Required := by
  refine collision 1 4 8 12 25 ?_
  decide +kernel

theorem step288409 : Forces 13 101 13 [1,3,0,10,5,12,7,0,6,8,9,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step288410 : Forces 13 101 13 [1,3,0,10,5,0,7,12,6,8,9,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step198567 : Forces 13 101 12 [1,3,0,10,5,0,7,0,6,8,9,2] [] Required := by
  refine splitGap ?_ step288407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288408⟩, True.intro⟩, True.intro⟩, step288409⟩, True.intro⟩, step288410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124719 : Forces 13 101 11 [1,3,0,10,5,0,7,0,6,8,9,2] [] Required := by
  refine advance 10 12 ?_ step198567
  decide +kernel

theorem step124720 : Forces 13 101 11 [1,3,0,0,5,10,7,0,6,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step124721 : Forces 13 101 11 [1,3,0,0,5,0,7,10,6,8,9,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step68320 : Forces 13 101 10 [1,3,0,0,5,0,7,0,6,8,9,2] [] Required := by
  refine splitGap ?_ step124717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124718⟩, step124719⟩, True.intro⟩, step124720⟩, True.intro⟩, step124721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32105 : Forces 13 101 9 [1,3,0,0,5,0,7,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step68315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68316⟩, step68317⟩, True.intro⟩, step68318⟩, True.intro⟩, step68319⟩, True.intro⟩, True.intro⟩, step68320⟩, True.intro⟩
  decide +kernel

theorem step68321 : Forces 13 101 10 [1,3,0,0,5,0,7,0,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step198568 : Forces 13 101 12 [1,3,9,0,5,0,7,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step198569 : Forces 13 101 12 [1,3,9,11,5,0,7,0,6,0,8,2] [] Required := by
  refine priced 5 [(1,p 0xc94a49325071e398a),(1,p 0x14a508420318c)] ?_
  decide +kernel

theorem step413747 : Forces 13 101 15 [1,3,9,0,5,11,7,0,6,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step413748 : Forces 13 101 15 [1,3,9,14,5,11,7,0,6,0,8,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step436249 : Forces 13 101 16 [1,3,9,0,5,11,7,14,6,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436250 : Forces 13 101 16 [1,3,9,15,5,11,7,14,6,0,8,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step436251 : Forces 13 101 16 [1,3,9,0,5,11,7,14,6,15,8,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step413749 : Forces 13 101 15 [1,3,9,0,5,11,7,14,6,0,8,2] [] Required := by
  refine splitGap ?_ step436249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436252 : Forces 13 101 16 [1,3,9,0,5,11,7,0,6,14,8,2] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step436253 : Forces 13 101 16 [1,3,9,15,5,11,7,0,6,14,8,2] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step436254 : Forces 13 101 16 [1,3,9,0,5,11,7,15,6,14,8,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step413750 : Forces 13 101 15 [1,3,9,0,5,11,7,0,6,14,8,2] [] Required := by
  refine splitGap ?_ step436252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436253⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368228 : Forces 13 101 14 [1,3,9,0,5,11,7,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step413747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step413748⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413749⟩, True.intro⟩, step413750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288411 : Forces 13 101 13 [1,3,9,0,5,11,7,0,6,0,8,2] [] Required := by
  refine advance 0 3 ?_ step368228
  decide +kernel

theorem step198570 : Forces 13 101 12 [1,3,9,0,5,11,7,0,6,0,8,2] [] Required := by
  refine advance 1 3 ?_ step288411
  decide +kernel

theorem step413751 : Forces 13 101 15 [1,3,9,0,5,0,7,11,6,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step436255 : Forces 13 101 16 [1,3,9,14,5,0,7,11,6,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step436256 : Forces 13 101 16 [1,3,9,14,5,15,7,11,6,0,8,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step436257 : Forces 13 101 16 [1,3,9,14,5,0,7,11,6,15,8,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step413752 : Forces 13 101 15 [1,3,9,14,5,0,7,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step436255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436256⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436258 : Forces 13 101 16 [1,3,9,0,5,14,7,11,6,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436259 : Forces 13 101 16 [1,3,9,15,5,14,7,11,6,0,8,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step436260 : Forces 13 101 16 [1,3,9,0,5,14,7,11,6,15,8,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step413753 : Forces 13 101 15 [1,3,9,0,5,14,7,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step436258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413754 : Forces 13 101 15 [1,3,9,0,5,0,7,11,6,14,8,2] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step368229 : Forces 13 101 14 [1,3,9,0,5,0,7,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step413751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step413752⟩, True.intro⟩, step413753⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288412 : Forces 13 101 13 [1,3,9,0,5,0,7,11,6,0,8,2] [] Required := by
  refine advance 0 3 ?_ step368229
  decide +kernel

theorem step198571 : Forces 13 101 12 [1,3,9,0,5,0,7,11,6,0,8,2] [] Required := by
  refine advance 1 3 ?_ step288412
  decide +kernel

theorem step413755 : Forces 13 101 15 [1,3,9,0,5,0,7,0,6,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step413756 : Forces 13 101 15 [1,3,9,14,5,0,7,0,6,11,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step413757 : Forces 13 101 15 [1,3,9,0,5,14,7,0,6,11,8,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step413758 : Forces 13 101 15 [1,3,9,0,5,0,7,14,6,11,8,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step368230 : Forces 13 101 14 [1,3,9,0,5,0,7,0,6,11,8,2] [] Required := by
  refine splitGap ?_ step413755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step413756⟩, True.intro⟩, step413757⟩, True.intro⟩, step413758⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288413 : Forces 13 101 13 [1,3,9,0,5,0,7,0,6,11,8,2] [] Required := by
  refine advance 0 3 ?_ step368230
  decide +kernel

theorem step198572 : Forces 13 101 12 [1,3,9,0,5,0,7,0,6,11,8,2] [] Required := by
  refine advance 1 3 ?_ step288413
  decide +kernel

theorem step124722 : Forces 13 101 11 [1,3,9,0,5,0,7,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step198568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step198569⟩, True.intro⟩, step198570⟩, True.intro⟩, step198571⟩, True.intro⟩, step198572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68322 : Forces 13 101 10 [1,3,9,0,5,0,7,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124722
  decide +kernel

theorem step198573 : Forces 13 101 12 [1,3,0,9,5,0,7,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step198574 : Forces 13 101 12 [1,3,11,9,5,0,7,0,6,0,8,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step288414 : Forces 13 101 13 [1,3,0,9,5,11,7,0,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step288415 : Forces 13 101 13 [1,3,12,9,5,11,7,0,6,0,8,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step288416 : Forces 13 101 13 [1,3,0,9,5,11,7,12,6,0,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step288417 : Forces 13 101 13 [1,3,0,9,5,11,7,0,6,12,8,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step198575 : Forces 13 101 12 [1,3,0,9,5,11,7,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step288414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288415⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288416⟩, True.intro⟩, step288417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288418 : Forces 13 101 13 [1,3,0,9,5,0,7,11,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step288419 : Forces 13 101 13 [1,3,12,9,5,0,7,11,6,0,8,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step288420 : Forces 13 101 13 [1,3,0,9,5,12,7,11,6,0,8,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step288421 : Forces 13 101 13 [1,3,0,9,5,0,7,11,6,12,8,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step198576 : Forces 13 101 12 [1,3,0,9,5,0,7,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step288418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288419⟩, True.intro⟩, True.intro⟩, step288420⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288422 : Forces 13 101 13 [1,3,0,9,5,0,7,0,6,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step288423 : Forces 13 101 13 [1,3,12,9,5,0,7,0,6,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step288424 : Forces 13 101 13 [1,3,0,9,5,12,7,0,6,11,8,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step288425 : Forces 13 101 13 [1,3,0,9,5,0,7,12,6,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step198577 : Forces 13 101 12 [1,3,0,9,5,0,7,0,6,11,8,2] [] Required := by
  refine splitGap ?_ step288422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288423⟩, True.intro⟩, True.intro⟩, step288424⟩, True.intro⟩, step288425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124723 : Forces 13 101 11 [1,3,0,9,5,0,7,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step198573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198574⟩, True.intro⟩, True.intro⟩, step198575⟩, True.intro⟩, step198576⟩, True.intro⟩, step198577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68323 : Forces 13 101 10 [1,3,0,9,5,0,7,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124723
  decide +kernel

theorem step198578 : Forces 13 101 12 [1,3,0,0,5,9,7,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step198579 : Forces 13 101 12 [1,3,11,0,5,9,7,0,6,0,8,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step198580 : Forces 13 101 12 [1,3,0,11,5,9,7,0,6,0,8,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step288426 : Forces 13 101 13 [1,3,0,0,5,9,7,11,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step288427 : Forces 13 101 13 [1,3,12,0,5,9,7,11,6,0,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step288428 : Forces 13 101 13 [1,3,0,12,5,9,7,11,6,0,8,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step288429 : Forces 13 101 13 [1,3,0,0,5,9,7,11,6,12,8,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step198581 : Forces 13 101 12 [1,3,0,0,5,9,7,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step288426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288427⟩, step288428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198582 : Forces 13 101 12 [1,3,0,0,5,9,7,0,6,11,8,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step124724 : Forces 13 101 11 [1,3,0,0,5,9,7,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step198578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198579⟩, step198580⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198581⟩, True.intro⟩, step198582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68324 : Forces 13 101 10 [1,3,0,0,5,9,7,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124724
  decide +kernel

theorem step198583 : Forces 13 101 12 [1,3,0,0,5,0,7,9,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step198584 : Forces 13 101 12 [1,3,11,0,5,0,7,9,6,0,8,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step198585 : Forces 13 101 12 [1,3,0,11,5,0,7,9,6,0,8,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step198586 : Forces 13 101 12 [1,3,0,0,5,11,7,9,6,0,8,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step198587 : Forces 13 101 12 [1,3,0,0,5,0,7,9,6,11,8,2] [] Required := by
  refine priced 9999 [(476,p 0x992628f2c518828c2),(476,p 0x990628d2c518828c2),(477,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step124725 : Forces 13 101 11 [1,3,0,0,5,0,7,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step198583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198584⟩, step198585⟩, True.intro⟩, step198586⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68325 : Forces 13 101 10 [1,3,0,0,5,0,7,9,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124725
  decide +kernel

theorem step198588 : Forces 13 101 12 [1,3,0,0,5,0,7,0,6,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step198589 : Forces 13 101 12 [1,3,11,0,5,0,7,0,6,9,8,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step288430 : Forces 13 101 13 [1,3,0,11,5,0,7,0,6,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step288431 : Forces 13 101 13 [1,3,12,11,5,0,7,0,6,9,8,2] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step288432 : Forces 13 101 13 [1,3,0,11,5,12,7,0,6,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step288433 : Forces 13 101 13 [1,3,0,11,5,0,7,12,6,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step198590 : Forces 13 101 12 [1,3,0,11,5,0,7,0,6,9,8,2] [] Required := by
  refine splitGap ?_ step288430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288431⟩, True.intro⟩, True.intro⟩, step288432⟩, True.intro⟩, step288433⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198591 : Forces 13 101 12 [1,3,0,0,5,11,7,0,6,9,8,2] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step198592 : Forces 13 101 12 [1,3,0,0,5,0,7,11,6,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step124726 : Forces 13 101 11 [1,3,0,0,5,0,7,0,6,9,8,2] [] Required := by
  refine splitGap ?_ step198588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198589⟩, step198590⟩, True.intro⟩, step198591⟩, True.intro⟩, step198592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68326 : Forces 13 101 10 [1,3,0,0,5,0,7,0,6,9,8,2] [] Required := by
  refine advance 10 12 ?_ step124726
  decide +kernel

theorem step32106 : Forces 13 101 9 [1,3,0,0,5,0,7,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step68321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68322⟩, step68323⟩, True.intro⟩, step68324⟩, True.intro⟩, step68325⟩, True.intro⟩, step68326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14423 : Forces 13 101 8 [1,3,0,0,5,0,7,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step32100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32101⟩, step32102⟩, True.intro⟩, step32103⟩, True.intro⟩, step32104⟩, True.intro⟩, step32105⟩, step32106⟩, True.intro⟩
  decide +kernel

theorem step32107 : Forces 13 101 9 [1,3,0,0,5,0,0,7,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb26292314826990628f2c518828c2),(1,p 0x65931492688e628d24418820c2),(1,p 0x19314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step32108 : Forces 13 101 9 [1,3,8,0,5,0,0,7,6,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x659314918a4154c831468c41852082902),(834,p 0xc94a5113463142108),(833,p 0x3252943c63182108)] ?_
  decide +kernel

theorem step32109 : Forces 13 101 9 [1,3,0,8,5,0,0,7,6,0,0,2] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step32110 : Forces 13 101 9 [1,3,0,0,5,8,0,7,6,0,0,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step32111 : Forces 13 101 9 [1,3,0,0,5,0,8,7,6,0,0,2] [] Required := by
  refine priced 10000 [(667,p 0x659314918a40a51c992628f2c518828c2),(333,p 0x659314918a40a51c992628d2c518828c2),(333,p 0x316b0c63091c318818c2)] ?_
  decide +kernel

theorem step32112 : Forces 13 101 9 [1,3,0,0,5,0,0,7,6,8,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d231682a990628d2c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step68327 : Forces 13 101 10 [1,3,0,0,5,0,0,7,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step68328 : Forces 13 101 10 [1,3,9,0,5,0,0,7,6,0,8,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step198593 : Forces 13 101 12 [1,3,0,9,5,0,0,7,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step198594 : Forces 13 101 12 [1,3,11,9,5,0,0,7,6,0,8,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step288434 : Forces 13 101 13 [1,3,0,9,5,11,0,7,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step288435 : Forces 13 101 13 [1,3,12,9,5,11,0,7,6,0,8,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step288436 : Forces 13 101 13 [1,3,0,9,5,11,12,7,6,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step288437 : Forces 13 101 13 [1,3,0,9,5,11,0,7,6,12,8,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step198595 : Forces 13 101 12 [1,3,0,9,5,11,0,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step288434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288435⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288436⟩, True.intro⟩, True.intro⟩, step288437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288438 : Forces 13 101 13 [1,3,0,9,5,0,11,7,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step288439 : Forces 13 101 13 [1,3,12,9,5,0,11,7,6,0,8,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step288440 : Forces 13 101 13 [1,3,0,9,5,12,11,7,6,0,8,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520528e34618830c2),(454,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step288441 : Forces 13 101 13 [1,3,0,9,5,0,11,7,6,12,8,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step198596 : Forces 13 101 12 [1,3,0,9,5,0,11,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step288438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288439⟩, True.intro⟩, True.intro⟩, step288440⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198597 : Forces 13 101 12 [1,3,0,9,5,0,0,7,6,11,8,2] [] Required := by
  refine priced 9999 [(833,p 0x154c831439882c518828c2),(278,p 0x1344731431882c518828c2),(833,p 0x318c)] ?_
  decide +kernel

theorem step124727 : Forces 13 101 11 [1,3,0,9,5,0,0,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step198593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198594⟩, True.intro⟩, True.intro⟩, step198595⟩, step198596⟩, True.intro⟩, True.intro⟩, step198597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68329 : Forces 13 101 10 [1,3,0,9,5,0,0,7,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124727
  decide +kernel

theorem step198598 : Forces 13 101 12 [1,3,0,0,5,9,0,7,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step198599 : Forces 13 101 12 [1,3,11,0,5,9,0,7,6,0,8,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step288442 : Forces 13 101 13 [1,3,0,11,5,9,0,7,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step288443 : Forces 13 101 13 [1,3,12,11,5,9,0,7,6,0,8,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step288444 : Forces 13 101 13 [1,3,0,11,5,9,12,7,6,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step288445 : Forces 13 101 13 [1,3,0,11,5,9,0,7,6,12,8,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step198600 : Forces 13 101 12 [1,3,0,11,5,9,0,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step288442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288443⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288444⟩, True.intro⟩, True.intro⟩, step288445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288446 : Forces 13 101 13 [1,3,0,0,5,9,11,7,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step449621 : Forces 13 101 18 [1,3,12,0,5,9,11,7,6,0,8,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449622 : Forces 13 101 18 [1,3,12,17,5,9,11,7,6,0,8,2] [] Required := by
  refine collision 0 4 5 9 33 ?_
  decide +kernel

theorem step449623 : Forces 13 101 18 [1,3,12,0,5,9,11,7,6,17,8,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step445886 : Forces 13 101 17 [1,3,12,0,5,9,11,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step449621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449622⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436261 : Forces 13 101 16 [1,3,12,0,5,9,11,7,6,0,8,2] [] Required := by
  refine advance 0 3 ?_ step445886
  decide +kernel

theorem step413759 : Forces 13 101 15 [1,3,12,0,5,9,11,7,6,0,8,2] [] Required := by
  refine advance 1 3 ?_ step436261
  decide +kernel

theorem step368231 : Forces 13 101 14 [1,3,12,0,5,9,11,7,6,0,8,2] [] Required := by
  refine advance 4 6 ?_ step413759
  decide +kernel

theorem step288447 : Forces 13 101 13 [1,3,12,0,5,9,11,7,6,0,8,2] [] Required := by
  refine advance 7 9 ?_ step368231
  decide +kernel

theorem step288448 : Forces 13 101 13 [1,3,0,12,5,9,11,7,6,0,8,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520528e34618830c2),(454,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step288449 : Forces 13 101 13 [1,3,0,0,5,9,11,7,6,12,8,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step198601 : Forces 13 101 12 [1,3,0,0,5,9,11,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step288446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288447⟩, step288448⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288450 : Forces 13 101 13 [1,3,0,0,5,9,0,7,6,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step288451 : Forces 13 101 13 [1,3,12,0,5,9,0,7,6,11,8,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step288452 : Forces 13 101 13 [1,3,0,12,5,9,0,7,6,11,8,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step288453 : Forces 13 101 13 [1,3,0,0,5,9,12,7,6,11,8,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step198602 : Forces 13 101 12 [1,3,0,0,5,9,0,7,6,11,8,2] [] Required := by
  refine splitGap ?_ step288450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288451⟩, step288452⟩, True.intro⟩, True.intro⟩, step288453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124728 : Forces 13 101 11 [1,3,0,0,5,9,0,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step198598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198599⟩, step198600⟩, True.intro⟩, True.intro⟩, step198601⟩, True.intro⟩, True.intro⟩, step198602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68330 : Forces 13 101 10 [1,3,0,0,5,9,0,7,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124728
  decide +kernel

theorem step198603 : Forces 13 101 12 [1,3,0,0,5,0,9,7,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step288454 : Forces 13 101 13 [1,3,11,0,5,0,9,7,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step288455 : Forces 13 101 13 [1,3,11,12,5,0,9,7,6,0,8,2] [] Required := by
  refine priced 1 [(1,p 0xa528318c)] ?_
  decide +kernel

theorem step288456 : Forces 13 101 13 [1,3,11,0,5,12,9,7,6,0,8,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step288457 : Forces 13 101 13 [1,3,11,0,5,0,9,7,6,12,8,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step198604 : Forces 13 101 12 [1,3,11,0,5,0,9,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step288454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step288455⟩, True.intro⟩, step288456⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198605 : Forces 13 101 12 [1,3,0,11,5,0,9,7,6,0,8,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step198606 : Forces 13 101 12 [1,3,0,0,5,11,9,7,6,0,8,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step198607 : Forces 13 101 12 [1,3,0,0,5,0,9,7,6,11,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step124729 : Forces 13 101 11 [1,3,0,0,5,0,9,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step198603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198604⟩, step198605⟩, True.intro⟩, step198606⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68331 : Forces 13 101 10 [1,3,0,0,5,0,9,7,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124729
  decide +kernel

theorem step68332 : Forces 13 101 10 [1,3,0,0,5,0,0,7,6,9,8,2] [] Required := by
  refine priced 9 [(1,p 0x2a990628d2c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step32113 : Forces 13 101 9 [1,3,0,0,5,0,0,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step68327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68328⟩, step68329⟩, True.intro⟩, step68330⟩, step68331⟩, True.intro⟩, True.intro⟩, step68332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14424 : Forces 13 101 8 [1,3,0,0,5,0,0,7,6,0,0,2] [] Required := by
  refine splitGap ?_ step32107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32108⟩, step32109⟩, True.intro⟩, step32110⟩, step32111⟩, True.intro⟩, True.intro⟩, step32112⟩, step32113⟩, True.intro⟩
  decide +kernel

end Pure13L101
