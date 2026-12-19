import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step88068 : Forces 13 101 10 [1,7,6,0,0,4,0,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62278a41852082902),(1,p 0x6594d320e61e68841842082102),(1,p 0x6534d11ce61a2908)] ?_
  decide +kernel

theorem step150390 : Forces 13 101 11 [1,7,6,9,0,4,0,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb299273111ca40a51852882942),(1,p 0x6594d320e61e3148),(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step150391 : Forces 13 101 11 [1,7,6,9,10,4,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step150392 : Forces 13 101 11 [1,7,6,9,0,4,10,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step150393 : Forces 13 101 11 [1,7,6,9,0,4,0,10,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step229674 : Forces 13 101 12 [1,7,6,9,0,4,0,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step229675 : Forces 13 101 12 [1,7,6,9,11,4,0,0,10,0,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step229676 : Forces 13 101 12 [1,7,6,9,0,4,11,0,10,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step323524 : Forces 13 101 13 [1,7,6,9,0,4,0,11,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step323525 : Forces 13 101 13 [1,7,6,9,12,4,0,11,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step323526 : Forces 13 101 13 [1,7,6,9,0,4,12,11,10,0,3,2] [] Required := by
  refine collision 0 4 6 8 23 ?_
  decide +kernel

theorem step323527 : Forces 13 101 13 [1,7,6,9,0,4,0,11,10,12,3,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step229677 : Forces 13 101 12 [1,7,6,9,0,4,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step323524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323525⟩, True.intro⟩, step323526⟩, True.intro⟩, True.intro⟩, step323527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229678 : Forces 13 101 12 [1,7,6,9,0,4,0,0,10,11,3,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step150394 : Forces 13 101 11 [1,7,6,9,0,4,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step229674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229675⟩, True.intro⟩, step229676⟩, step229677⟩, True.intro⟩, step229678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150395 : Forces 13 101 11 [1,7,6,9,0,4,0,0,0,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step88069 : Forces 13 101 10 [1,7,6,9,0,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step150390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150391⟩, True.intro⟩, step150392⟩, step150393⟩, step150394⟩, step150395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88070 : Forces 13 101 10 [1,7,6,0,9,4,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step88071 : Forces 13 101 10 [1,7,6,0,0,4,9,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step150396 : Forces 13 101 11 [1,7,6,0,0,4,0,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step229679 : Forces 13 101 12 [1,7,6,10,0,4,0,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step229680 : Forces 13 101 12 [1,7,6,10,11,4,0,9,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step229681 : Forces 13 101 12 [1,7,6,10,0,4,11,9,0,0,3,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step323528 : Forces 13 101 13 [1,7,6,10,0,4,0,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step323529 : Forces 13 101 13 [1,7,6,10,12,4,0,9,11,0,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step323530 : Forces 13 101 13 [1,7,6,10,0,4,12,9,11,0,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step323531 : Forces 13 101 13 [1,7,6,10,0,4,0,9,11,12,3,2] [] Required := by
  refine collision 1 4 8 10 23 ?_
  decide +kernel

theorem step229682 : Forces 13 101 12 [1,7,6,10,0,4,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step323528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323529⟩, True.intro⟩, step323530⟩, True.intro⟩, True.intro⟩, step323531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229683 : Forces 13 101 12 [1,7,6,10,0,4,0,9,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step150397 : Forces 13 101 11 [1,7,6,10,0,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step229679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229680⟩, True.intro⟩, step229681⟩, True.intro⟩, step229682⟩, step229683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150398 : Forces 13 101 11 [1,7,6,0,10,4,0,9,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step150399 : Forces 13 101 11 [1,7,6,0,0,4,10,9,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step229684 : Forces 13 101 12 [1,7,6,0,0,4,0,9,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step323532 : Forces 13 101 13 [1,7,6,11,0,4,0,9,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step323533 : Forces 13 101 13 [1,7,6,11,12,4,0,9,10,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step323534 : Forces 13 101 13 [1,7,6,11,0,4,12,9,10,0,3,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step323535 : Forces 13 101 13 [1,7,6,11,0,4,0,9,10,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step229685 : Forces 13 101 12 [1,7,6,11,0,4,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step323532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323533⟩, True.intro⟩, step323534⟩, True.intro⟩, True.intro⟩, step323535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323536 : Forces 13 101 13 [1,7,6,0,11,4,0,9,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step323537 : Forces 13 101 13 [1,7,6,12,11,4,0,9,10,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step450362 : Forces 13 101 18 [1,7,6,0,11,4,12,9,10,0,3,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450363 : Forces 13 101 18 [1,7,6,17,11,4,12,9,10,0,3,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step450364 : Forces 13 101 18 [1,7,6,0,11,4,12,9,10,17,3,2] [] Required := by
  refine collision 4 7 8 10 27 ?_
  decide +kernel

theorem step448623 : Forces 13 101 17 [1,7,6,0,11,4,12,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step450362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450363⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442259 : Forces 13 101 16 [1,7,6,0,11,4,12,9,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step448623
  decide +kernel

theorem step426255 : Forces 13 101 15 [1,7,6,0,11,4,12,9,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step442259
  decide +kernel

theorem step390634 : Forces 13 101 14 [1,7,6,0,11,4,12,9,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step426255
  decide +kernel

theorem step323538 : Forces 13 101 13 [1,7,6,0,11,4,12,9,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step390634
  decide +kernel

theorem step323539 : Forces 13 101 13 [1,7,6,0,11,4,0,9,10,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step229686 : Forces 13 101 12 [1,7,6,0,11,4,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step323536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step323537⟩, True.intro⟩, True.intro⟩, step323538⟩, True.intro⟩, True.intro⟩, step323539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323540 : Forces 13 101 13 [1,7,6,0,0,4,11,9,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step448624 : Forces 13 101 17 [1,7,6,12,0,4,11,9,10,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step448625 : Forces 13 101 17 [1,7,6,12,16,4,11,9,10,0,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step448626 : Forces 13 101 17 [1,7,6,12,0,4,11,9,10,16,3,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step442260 : Forces 13 101 16 [1,7,6,12,0,4,11,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step448624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426256 : Forces 13 101 15 [1,7,6,12,0,4,11,9,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step442260
  decide +kernel

theorem step390635 : Forces 13 101 14 [1,7,6,12,0,4,11,9,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step426256
  decide +kernel

theorem step323541 : Forces 13 101 13 [1,7,6,12,0,4,11,9,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step390635
  decide +kernel

theorem step450365 : Forces 13 101 18 [1,7,6,0,12,4,11,9,10,0,3,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450366 : Forces 13 101 18 [1,7,6,17,12,4,11,9,10,0,3,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step450367 : Forces 13 101 18 [1,7,6,0,12,4,11,9,10,17,3,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step448627 : Forces 13 101 17 [1,7,6,0,12,4,11,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step450365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442261 : Forces 13 101 16 [1,7,6,0,12,4,11,9,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step448627
  decide +kernel

theorem step426257 : Forces 13 101 15 [1,7,6,0,12,4,11,9,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step442261
  decide +kernel

theorem step390636 : Forces 13 101 14 [1,7,6,0,12,4,11,9,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step426257
  decide +kernel

theorem step323542 : Forces 13 101 13 [1,7,6,0,12,4,11,9,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step390636
  decide +kernel

theorem step323543 : Forces 13 101 13 [1,7,6,0,0,4,11,9,10,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step229687 : Forces 13 101 12 [1,7,6,0,0,4,11,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step323540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step323541⟩, step323542⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229688 : Forces 13 101 12 [1,7,6,0,0,4,0,9,10,11,3,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step150400 : Forces 13 101 11 [1,7,6,0,0,4,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step229684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step229685⟩, step229686⟩, True.intro⟩, step229687⟩, True.intro⟩, True.intro⟩, step229688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150401 : Forces 13 101 11 [1,7,6,0,0,4,0,9,0,10,3,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step88072 : Forces 13 101 10 [1,7,6,0,0,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step150396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150397⟩, step150398⟩, True.intro⟩, step150399⟩, True.intro⟩, step150400⟩, step150401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150402 : Forces 13 101 11 [1,7,6,0,0,4,0,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step229689 : Forces 13 101 12 [1,7,6,10,0,4,0,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step229690 : Forces 13 101 12 [1,7,6,10,11,4,0,0,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step323544 : Forces 13 101 13 [1,7,6,10,0,4,11,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step323545 : Forces 13 101 13 [1,7,6,10,12,4,11,0,9,0,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step323546 : Forces 13 101 13 [1,7,6,10,0,4,11,12,9,0,3,2] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step323547 : Forces 13 101 13 [1,7,6,10,0,4,11,0,9,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step229691 : Forces 13 101 12 [1,7,6,10,0,4,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step323544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323545⟩, True.intro⟩, True.intro⟩, step323546⟩, True.intro⟩, step323547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323548 : Forces 13 101 13 [1,7,6,10,0,4,0,11,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step323549 : Forces 13 101 13 [1,7,6,10,12,4,0,11,9,0,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step323550 : Forces 13 101 13 [1,7,6,10,0,4,12,11,9,0,3,2] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step323551 : Forces 13 101 13 [1,7,6,10,0,4,0,11,9,12,3,2] [] Required := by
  refine collision 0 4 8 11 24 ?_
  decide +kernel

theorem step229692 : Forces 13 101 12 [1,7,6,10,0,4,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step323548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323549⟩, True.intro⟩, step323550⟩, True.intro⟩, True.intro⟩, step323551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229693 : Forces 13 101 12 [1,7,6,10,0,4,0,0,9,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step150403 : Forces 13 101 11 [1,7,6,10,0,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step229689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229690⟩, True.intro⟩, step229691⟩, step229692⟩, True.intro⟩, step229693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150404 : Forces 13 101 11 [1,7,6,0,10,4,0,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step150405 : Forces 13 101 11 [1,7,6,0,0,4,10,0,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step229694 : Forces 13 101 12 [1,7,6,0,0,4,0,10,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step323552 : Forces 13 101 13 [1,7,6,11,0,4,0,10,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step323553 : Forces 13 101 13 [1,7,6,11,12,4,0,10,9,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step442262 : Forces 13 101 16 [1,7,6,11,0,4,12,10,9,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step442263 : Forces 13 101 16 [1,7,6,11,15,4,12,10,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step442264 : Forces 13 101 16 [1,7,6,11,0,4,12,10,9,15,3,2] [] Required := by
  refine collision 1 4 8 10 24 ?_
  decide +kernel

theorem step426258 : Forces 13 101 15 [1,7,6,11,0,4,12,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step442262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442263⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390637 : Forces 13 101 14 [1,7,6,11,0,4,12,10,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step426258
  decide +kernel

theorem step323554 : Forces 13 101 13 [1,7,6,11,0,4,12,10,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step390637
  decide +kernel

theorem step323555 : Forces 13 101 13 [1,7,6,11,0,4,0,10,9,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step229695 : Forces 13 101 12 [1,7,6,11,0,4,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step323552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323553⟩, True.intro⟩, step323554⟩, True.intro⟩, True.intro⟩, step323555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323556 : Forces 13 101 13 [1,7,6,0,11,4,0,10,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step323557 : Forces 13 101 13 [1,7,6,12,11,4,0,10,9,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step450368 : Forces 13 101 18 [1,7,6,0,11,4,12,10,9,0,3,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450369 : Forces 13 101 18 [1,7,6,17,11,4,12,10,9,0,3,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step450370 : Forces 13 101 18 [1,7,6,0,11,4,12,10,9,17,3,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step448628 : Forces 13 101 17 [1,7,6,0,11,4,12,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step450368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442265 : Forces 13 101 16 [1,7,6,0,11,4,12,10,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step448628
  decide +kernel

theorem step426259 : Forces 13 101 15 [1,7,6,0,11,4,12,10,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step442265
  decide +kernel

theorem step390638 : Forces 13 101 14 [1,7,6,0,11,4,12,10,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step426259
  decide +kernel

theorem step323558 : Forces 13 101 13 [1,7,6,0,11,4,12,10,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step390638
  decide +kernel

theorem step323559 : Forces 13 101 13 [1,7,6,0,11,4,0,10,9,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step229696 : Forces 13 101 12 [1,7,6,0,11,4,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step323556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step323557⟩, True.intro⟩, True.intro⟩, step323558⟩, True.intro⟩, True.intro⟩, step323559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323560 : Forces 13 101 13 [1,7,6,0,0,4,11,10,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step323561 : Forces 13 101 13 [1,7,6,12,0,4,11,10,9,0,3,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step450371 : Forces 13 101 18 [1,7,6,0,12,4,11,10,9,0,3,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450372 : Forces 13 101 18 [1,7,6,17,12,4,11,10,9,0,3,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step450839 : Forces 13 101 19 [1,7,6,0,12,4,11,10,9,17,3,2] [18] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step450840 : Forces 13 101 19 [1,7,6,18,12,4,11,10,9,17,3,2] [] Required := by
  refine collision 1 4 8 12 31 ?_
  decide +kernel

theorem step450373 : Forces 13 101 18 [1,7,6,0,12,4,11,10,9,17,3,2] [] Required := by
  refine splitGap ?_ step450839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448629 : Forces 13 101 17 [1,7,6,0,12,4,11,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step450371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442266 : Forces 13 101 16 [1,7,6,0,12,4,11,10,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step448629
  decide +kernel

theorem step426260 : Forces 13 101 15 [1,7,6,0,12,4,11,10,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step442266
  decide +kernel

theorem step390639 : Forces 13 101 14 [1,7,6,0,12,4,11,10,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step426260
  decide +kernel

theorem step323562 : Forces 13 101 13 [1,7,6,0,12,4,11,10,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step390639
  decide +kernel

theorem step323563 : Forces 13 101 13 [1,7,6,0,0,4,11,10,9,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step229697 : Forces 13 101 12 [1,7,6,0,0,4,11,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step323560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step323561⟩, step323562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229698 : Forces 13 101 12 [1,7,6,0,0,4,0,10,9,11,3,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step150406 : Forces 13 101 11 [1,7,6,0,0,4,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step229694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step229695⟩, step229696⟩, True.intro⟩, step229697⟩, True.intro⟩, True.intro⟩, step229698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150407 : Forces 13 101 11 [1,7,6,0,0,4,0,0,9,10,3,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step88073 : Forces 13 101 10 [1,7,6,0,0,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step150402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150403⟩, step150404⟩, True.intro⟩, step150405⟩, step150406⟩, True.intro⟩, step150407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88074 : Forces 13 101 10 [1,7,6,0,0,4,0,0,0,9,3,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step42541 : Forces 13 101 9 [1,7,6,0,0,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step88068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step88069⟩, step88070⟩, True.intro⟩, step88071⟩, step88072⟩, step88073⟩, step88074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19189 : Forces 13 101 8 [1,7,6,0,0,4,0,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step42541
  decide +kernel

theorem step42542 : Forces 13 101 9 [1,0,6,7,0,4,0,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e622394814a3162882),(1,p 0x32ca6990730f18a4122082),(1,p 0x329a688e730d14a40e1882)] ?_
  decide +kernel

theorem step42543 : Forces 13 101 9 [1,8,6,7,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x6534d11ce61a2948),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step42544 : Forces 13 101 9 [1,0,6,7,8,4,0,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step88075 : Forces 13 101 10 [1,0,6,7,0,4,8,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step88076 : Forces 13 101 10 [1,9,6,7,0,4,8,0,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x6594c941c420c3c62902946),(1,p 0x32aa6420e21061a3148),(1,p 0x264210)] ?_
  decide +kernel

theorem step88077 : Forces 13 101 10 [1,0,6,7,9,4,8,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step150408 : Forces 13 101 11 [1,0,6,7,0,4,8,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step150409 : Forces 13 101 11 [1,10,6,7,0,4,8,9,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step150410 : Forces 13 101 11 [1,0,6,7,10,4,8,9,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step150411 : Forces 13 101 11 [1,0,6,7,0,4,8,9,10,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step150412 : Forces 13 101 11 [1,0,6,7,0,4,8,9,0,10,3,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step88078 : Forces 13 101 10 [1,0,6,7,0,4,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step150408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150409⟩, True.intro⟩, True.intro⟩, step150410⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150411⟩, step150412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88079 : Forces 13 101 10 [1,0,6,7,0,4,8,0,9,0,3,2] [] Required := by
  refine priced 50 [(2,p 0x1931492a4a0e25061e314818a3122082),(3,p 0x193149264a0e25061e314818a3122082),(2,p 0x193149264a0e25061e314814a3122082),(1,p 0xc98a493250710830d14a4122082),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step88080 : Forces 13 101 10 [1,0,6,7,0,4,8,0,0,9,3,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step42545 : Forces 13 101 9 [1,0,6,7,0,4,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step88075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88076⟩, True.intro⟩, True.intro⟩, step88077⟩, True.intro⟩, True.intro⟩, step88078⟩, step88079⟩, step88080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88081 : Forces 13 101 10 [1,0,6,7,0,4,0,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step229699 : Forces 13 101 12 [1,9,6,7,0,4,0,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step229700 : Forces 13 101 12 [1,9,6,7,11,4,0,8,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step229701 : Forces 13 101 12 [1,9,6,7,0,4,11,8,0,0,3,2] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step323564 : Forces 13 101 13 [1,9,6,7,0,4,0,8,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step323565 : Forces 13 101 13 [1,9,6,7,12,4,0,8,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step323566 : Forces 13 101 13 [1,9,6,7,0,4,12,8,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step323567 : Forces 13 101 13 [1,9,6,7,0,4,0,8,11,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step229702 : Forces 13 101 12 [1,9,6,7,0,4,0,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step323564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323565⟩, True.intro⟩, step323566⟩, True.intro⟩, True.intro⟩, step323567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229703 : Forces 13 101 12 [1,9,6,7,0,4,0,8,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step150413 : Forces 13 101 11 [1,9,6,7,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step229699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229700⟩, True.intro⟩, step229701⟩, True.intro⟩, step229702⟩, step229703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88082 : Forces 13 101 10 [1,9,6,7,0,4,0,8,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150413
  decide +kernel

theorem step88083 : Forces 13 101 10 [1,0,6,7,9,4,0,8,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step88084 : Forces 13 101 10 [1,0,6,7,0,4,9,8,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step150414 : Forces 13 101 11 [1,0,6,7,0,4,0,8,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step150415 : Forces 13 101 11 [1,10,6,7,0,4,0,8,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step150416 : Forces 13 101 11 [1,0,6,7,10,4,0,8,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step229704 : Forces 13 101 12 [1,0,6,7,0,4,10,8,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step229705 : Forces 13 101 12 [1,11,6,7,0,4,10,8,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step229706 : Forces 13 101 12 [1,0,6,7,11,4,10,8,9,0,3,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step229707 : Forces 13 101 12 [1,0,6,7,0,4,10,8,9,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step150417 : Forces 13 101 11 [1,0,6,7,0,4,10,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step229704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step229705⟩, True.intro⟩, True.intro⟩, step229706⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150418 : Forces 13 101 11 [1,0,6,7,0,4,0,8,9,10,3,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step88085 : Forces 13 101 10 [1,0,6,7,0,4,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step150414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150415⟩, True.intro⟩, True.intro⟩, step150416⟩, True.intro⟩, step150417⟩, True.intro⟩, True.intro⟩, step150418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150419 : Forces 13 101 11 [1,0,6,7,0,4,0,8,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step150420 : Forces 13 101 11 [1,10,6,7,0,4,0,8,0,9,3,2] [] Required := by
  refine priced 10000 [(333,p 0xc96941120e61a3148),(334,p 0xc9694111ce61a3148),(333,p 0x325250447398314a),(3333,p 0x4a523c7398314a)] ?_
  decide +kernel

theorem step150421 : Forces 13 101 11 [1,0,6,7,10,4,0,8,0,9,3,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step150422 : Forces 13 101 11 [1,0,6,7,0,4,10,8,0,9,3,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step150423 : Forces 13 101 11 [1,0,6,7,0,4,0,8,10,9,3,2] [] Required := by
  refine priced 40 [(3,p 0x1120e61e314818a3122082),(3,p 0x1120e61e314814a3122082),(1,p 0x2239cc14a50e1882),(7,p 0x39ce)] ?_
  decide +kernel

theorem step88086 : Forces 13 101 10 [1,0,6,7,0,4,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step150419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150420⟩, True.intro⟩, True.intro⟩, step150421⟩, True.intro⟩, step150422⟩, True.intro⟩, step150423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42546 : Forces 13 101 9 [1,0,6,7,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step88081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88082⟩, True.intro⟩, True.intro⟩, step88083⟩, True.intro⟩, step88084⟩, True.intro⟩, step88085⟩, step88086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88087 : Forces 13 101 10 [1,0,6,7,0,4,0,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e622394814a3162882),(1,p 0x19314926990730f18a4122082),(1,p 0x314a2688e730d14a40e1882)] ?_
  decide +kernel

theorem step229708 : Forces 13 101 12 [1,9,6,7,0,4,0,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step229709 : Forces 13 101 12 [1,9,6,7,11,4,0,0,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step229710 : Forces 13 101 12 [1,9,6,7,0,4,11,0,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step323568 : Forces 13 101 13 [1,9,6,7,0,4,0,11,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step323569 : Forces 13 101 13 [1,9,6,7,12,4,0,11,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step323570 : Forces 13 101 13 [1,9,6,7,0,4,12,11,8,0,3,2] [] Required := by
  refine collision 0 4 6 8 23 ?_
  decide +kernel

theorem step323571 : Forces 13 101 13 [1,9,6,7,0,4,0,11,8,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step229711 : Forces 13 101 12 [1,9,6,7,0,4,0,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step323568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323569⟩, True.intro⟩, step323570⟩, True.intro⟩, True.intro⟩, step323571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229712 : Forces 13 101 12 [1,9,6,7,0,4,0,0,8,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step150424 : Forces 13 101 11 [1,9,6,7,0,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step229708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229709⟩, True.intro⟩, step229710⟩, step229711⟩, True.intro⟩, step229712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88088 : Forces 13 101 10 [1,9,6,7,0,4,0,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150424
  decide +kernel

theorem step88089 : Forces 13 101 10 [1,0,6,7,9,4,0,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step88090 : Forces 13 101 10 [1,0,6,7,0,4,9,0,8,0,3,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step150425 : Forces 13 101 11 [1,0,6,7,0,4,0,9,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step150426 : Forces 13 101 11 [1,10,6,7,0,4,0,9,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step150427 : Forces 13 101 11 [1,0,6,7,10,4,0,9,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step150428 : Forces 13 101 11 [1,0,6,7,0,4,10,9,8,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x32629229481e314818a3122082)] ?_
  decide +kernel

theorem step150429 : Forces 13 101 11 [1,0,6,7,0,4,0,9,8,10,3,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step88091 : Forces 13 101 10 [1,0,6,7,0,4,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step150425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150426⟩, True.intro⟩, True.intro⟩, step150427⟩, True.intro⟩, step150428⟩, True.intro⟩, True.intro⟩, step150429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88092 : Forces 13 101 10 [1,0,6,7,0,4,0,0,8,9,3,2] [] Required := by
  refine priced 10000 [(417,p 0x65524e61e394818a3122082),(416,p 0x55120e61e314818a3122082),(1250,p 0x2688e730d14a40e1882)] ?_
  decide +kernel

theorem step42547 : Forces 13 101 9 [1,0,6,7,0,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step88087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88088⟩, True.intro⟩, True.intro⟩, step88089⟩, True.intro⟩, step88090⟩, step88091⟩, True.intro⟩, step88092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42548 : Forces 13 101 9 [1,0,6,7,0,4,0,0,0,8,3,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step19190 : Forces 13 101 8 [1,0,6,7,0,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step42542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42543⟩, True.intro⟩, True.intro⟩, step42544⟩, True.intro⟩, step42545⟩, step42546⟩, step42547⟩, step42548⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
