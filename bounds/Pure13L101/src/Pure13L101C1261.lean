import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37578 : Forces 13 101 9 [1,0,0,7,0,3,0,5,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step139503 : Forces 13 101 11 [1,8,0,7,0,3,0,5,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step216652 : Forces 13 101 12 [1,8,10,7,0,3,0,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step216653 : Forces 13 101 12 [1,8,10,7,11,3,0,5,0,0,4,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step216654 : Forces 13 101 12 [1,8,10,7,0,3,11,5,0,0,4,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step309466 : Forces 13 101 13 [1,8,10,7,0,3,0,5,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step309467 : Forces 13 101 13 [1,8,10,7,12,3,0,5,11,0,4,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step309468 : Forces 13 101 13 [1,8,10,7,0,3,12,5,11,0,4,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step309469 : Forces 13 101 13 [1,8,10,7,0,3,0,5,11,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step216655 : Forces 13 101 12 [1,8,10,7,0,3,0,5,11,0,4,2] [] Required := by
  refine splitGap ?_ step309466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309467⟩, True.intro⟩, step309468⟩, True.intro⟩, True.intro⟩, step309469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216656 : Forces 13 101 12 [1,8,10,7,0,3,0,5,0,11,4,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step139504 : Forces 13 101 11 [1,8,10,7,0,3,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step216652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216653⟩, True.intro⟩, step216654⟩, True.intro⟩, step216655⟩, step216656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216657 : Forces 13 101 12 [1,8,0,7,10,3,0,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step216658 : Forces 13 101 12 [1,8,11,7,10,3,0,5,0,0,4,2] [] Required := by
  refine collision 0 3 3 6 20 ?_
  decide +kernel

theorem step216659 : Forces 13 101 12 [1,8,0,7,10,3,11,5,0,0,4,2] [] Required := by
  refine priced 9998 [(339,p 0xcb2625031271893094944a4844718838c2),(169,p 0x32c96940949c4a4c3c618830c2),(1187,p 0x194c94a020c6)] ?_
  decide +kernel

theorem step309470 : Forces 13 101 13 [1,8,0,7,10,3,0,5,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step309471 : Forces 13 101 13 [1,8,12,7,10,3,0,5,11,0,4,2] [] Required := by
  refine collision 1 3 3 6 20 ?_
  decide +kernel

theorem step309472 : Forces 13 101 13 [1,8,0,7,10,3,12,5,11,0,4,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step309473 : Forces 13 101 13 [1,8,0,7,10,3,0,5,11,12,4,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step216660 : Forces 13 101 12 [1,8,0,7,10,3,0,5,11,0,4,2] [] Required := by
  refine splitGap ?_ step309470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309471⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309472⟩, True.intro⟩, True.intro⟩, step309473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216661 : Forces 13 101 12 [1,8,0,7,10,3,0,5,0,11,4,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step139505 : Forces 13 101 11 [1,8,0,7,10,3,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step216657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216658⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216659⟩, True.intro⟩, step216660⟩, step216661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216662 : Forces 13 101 12 [1,8,0,7,0,3,10,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step216663 : Forces 13 101 12 [1,8,11,7,0,3,10,5,0,0,4,2] [] Required := by
  refine collision 2 4 5 8 18 ?_
  decide +kernel

theorem step216664 : Forces 13 101 12 [1,8,0,7,11,3,10,5,0,0,4,2] [] Required := by
  refine collision 3 5 5 8 18 ?_
  decide +kernel

theorem step309474 : Forces 13 101 13 [1,8,0,7,0,3,10,5,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step420594 : Forces 13 101 15 [1,8,12,7,0,3,10,5,11,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step420595 : Forces 13 101 15 [1,8,12,7,14,3,10,5,11,0,4,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step420596 : Forces 13 101 15 [1,8,12,7,0,3,10,5,11,14,4,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step381254 : Forces 13 101 14 [1,8,12,7,0,3,10,5,11,0,4,2] [] Required := by
  refine splitGap ?_ step420594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309475 : Forces 13 101 13 [1,8,12,7,0,3,10,5,11,0,4,2] [] Required := by
  refine advance 5 7 ?_ step381254
  decide +kernel

theorem step309476 : Forces 13 101 13 [1,8,0,7,12,3,10,5,11,0,4,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step309477 : Forces 13 101 13 [1,8,0,7,0,3,10,5,11,12,4,2] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step216665 : Forces 13 101 12 [1,8,0,7,0,3,10,5,11,0,4,2] [] Required := by
  refine splitGap ?_ step309474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309475⟩, True.intro⟩, step309476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216666 : Forces 13 101 12 [1,8,0,7,0,3,10,5,0,11,4,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step139506 : Forces 13 101 11 [1,8,0,7,0,3,10,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step216662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216663⟩, True.intro⟩, step216664⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216665⟩, step216666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216667 : Forces 13 101 12 [1,8,0,7,0,3,0,5,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step309478 : Forces 13 101 13 [1,8,11,7,0,3,0,5,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step309479 : Forces 13 101 13 [1,8,11,7,12,3,0,5,10,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step309480 : Forces 13 101 13 [1,8,11,7,0,3,12,5,10,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step309481 : Forces 13 101 13 [1,8,11,7,0,3,0,5,10,12,4,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step216668 : Forces 13 101 12 [1,8,11,7,0,3,0,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step309478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309479⟩, True.intro⟩, step309480⟩, True.intro⟩, True.intro⟩, step309481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309482 : Forces 13 101 13 [1,8,0,7,11,3,0,5,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step309483 : Forces 13 101 13 [1,8,12,7,11,3,0,5,10,0,4,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step309484 : Forces 13 101 13 [1,8,0,7,11,3,12,5,10,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step309485 : Forces 13 101 13 [1,8,0,7,11,3,0,5,10,12,4,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step216669 : Forces 13 101 12 [1,8,0,7,11,3,0,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step309482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309483⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309484⟩, True.intro⟩, True.intro⟩, step309485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309486 : Forces 13 101 13 [1,8,0,7,0,3,11,5,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step309487 : Forces 13 101 13 [1,8,12,7,0,3,11,5,10,0,4,2] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step309488 : Forces 13 101 13 [1,8,0,7,12,3,11,5,10,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step309489 : Forces 13 101 13 [1,8,0,7,0,3,11,5,10,12,4,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step216670 : Forces 13 101 12 [1,8,0,7,0,3,11,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step309486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309487⟩, True.intro⟩, step309488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216671 : Forces 13 101 12 [1,8,0,7,0,3,0,5,10,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step139507 : Forces 13 101 11 [1,8,0,7,0,3,0,5,10,0,4,2] [] Required := by
  refine splitGap ?_ step216667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216668⟩, True.intro⟩, step216669⟩, True.intro⟩, step216670⟩, True.intro⟩, True.intro⟩, step216671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216672 : Forces 13 101 12 [1,8,0,7,0,3,0,5,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step309490 : Forces 13 101 13 [1,8,11,7,0,3,0,5,0,10,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step309491 : Forces 13 101 13 [1,8,11,7,12,3,0,5,0,10,4,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step309492 : Forces 13 101 13 [1,8,11,7,0,3,12,5,0,10,4,2] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step309493 : Forces 13 101 13 [1,8,11,7,0,3,0,5,12,10,4,2] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step216673 : Forces 13 101 12 [1,8,11,7,0,3,0,5,0,10,4,2] [] Required := by
  refine splitGap ?_ step309490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309491⟩, True.intro⟩, step309492⟩, True.intro⟩, step309493⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216674 : Forces 13 101 12 [1,8,0,7,11,3,0,5,0,10,4,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step216675 : Forces 13 101 12 [1,8,0,7,0,3,11,5,0,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step216676 : Forces 13 101 12 [1,8,0,7,0,3,0,5,11,10,4,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step139508 : Forces 13 101 11 [1,8,0,7,0,3,0,5,0,10,4,2] [] Required := by
  refine splitGap ?_ step216672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216673⟩, True.intro⟩, step216674⟩, True.intro⟩, step216675⟩, True.intro⟩, step216676⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79110 : Forces 13 101 10 [1,8,0,7,0,3,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step139503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139504⟩, True.intro⟩, step139505⟩, True.intro⟩, step139506⟩, True.intro⟩, step139507⟩, step139508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37579 : Forces 13 101 9 [1,8,0,7,0,3,0,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step79110
  decide +kernel

theorem step79111 : Forces 13 101 10 [1,0,8,7,0,3,0,5,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step216677 : Forces 13 101 12 [1,9,8,7,0,3,0,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step216678 : Forces 13 101 12 [1,9,8,7,11,3,0,5,0,0,4,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step216679 : Forces 13 101 12 [1,9,8,7,0,3,11,5,0,0,4,2] [] Required := by
  refine priced 3 [(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step309494 : Forces 13 101 13 [1,9,8,7,0,3,0,5,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step309495 : Forces 13 101 13 [1,9,8,7,12,3,0,5,11,0,4,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step309496 : Forces 13 101 13 [1,9,8,7,0,3,12,5,11,0,4,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step309497 : Forces 13 101 13 [1,9,8,7,0,3,0,5,11,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step216680 : Forces 13 101 12 [1,9,8,7,0,3,0,5,11,0,4,2] [] Required := by
  refine splitGap ?_ step309494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309495⟩, True.intro⟩, step309496⟩, True.intro⟩, True.intro⟩, step309497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216681 : Forces 13 101 12 [1,9,8,7,0,3,0,5,0,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step139509 : Forces 13 101 11 [1,9,8,7,0,3,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step216677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216678⟩, True.intro⟩, step216679⟩, True.intro⟩, step216680⟩, step216681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79112 : Forces 13 101 10 [1,9,8,7,0,3,0,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step139509
  decide +kernel

theorem step79113 : Forces 13 101 10 [1,0,8,7,9,3,0,5,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step139510 : Forces 13 101 11 [1,0,8,7,0,3,9,5,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step139511 : Forces 13 101 11 [1,10,8,7,0,3,9,5,0,0,4,2] [] Required := by
  refine priced 10000 [(3333,p 0x65325281a2948),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step139512 : Forces 13 101 11 [1,0,8,7,10,3,9,5,0,0,4,2] [] Required := by
  refine collision 3 5 5 8 17 ?_
  decide +kernel

theorem step139513 : Forces 13 101 11 [1,0,8,7,0,3,9,5,10,0,4,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step139514 : Forces 13 101 11 [1,0,8,7,0,3,9,5,0,10,4,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step79114 : Forces 13 101 10 [1,0,8,7,0,3,9,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step139510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139511⟩, True.intro⟩, True.intro⟩, step139512⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139513⟩, step139514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139515 : Forces 13 101 11 [1,0,8,7,0,3,0,5,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step309498 : Forces 13 101 13 [1,10,8,7,0,3,0,5,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step309499 : Forces 13 101 13 [1,10,8,7,12,3,0,5,9,0,4,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step309500 : Forces 13 101 13 [1,10,8,7,0,3,12,5,9,0,4,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step309501 : Forces 13 101 13 [1,10,8,7,0,3,0,5,9,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step216682 : Forces 13 101 12 [1,10,8,7,0,3,0,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step309498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309499⟩, True.intro⟩, step309500⟩, True.intro⟩, True.intro⟩, step309501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139516 : Forces 13 101 11 [1,10,8,7,0,3,0,5,9,0,4,2] [] Required := by
  refine advance 0 2 ?_ step216682
  decide +kernel

theorem step139517 : Forces 13 101 11 [1,0,8,7,10,3,0,5,9,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step139518 : Forces 13 101 11 [1,0,8,7,0,3,10,5,9,0,4,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step139519 : Forces 13 101 11 [1,0,8,7,0,3,0,5,9,10,4,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step79115 : Forces 13 101 10 [1,0,8,7,0,3,0,5,9,0,4,2] [] Required := by
  refine splitGap ?_ step139515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139516⟩, True.intro⟩, True.intro⟩, step139517⟩, True.intro⟩, step139518⟩, True.intro⟩, True.intro⟩, step139519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79116 : Forces 13 101 10 [1,0,8,7,0,3,0,5,0,9,4,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step37580 : Forces 13 101 9 [1,0,8,7,0,3,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step79111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79112⟩, True.intro⟩, True.intro⟩, step79113⟩, True.intro⟩, step79114⟩, True.intro⟩, step79115⟩, step79116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37581 : Forces 13 101 9 [1,0,0,7,8,3,0,5,0,0,4,2] [] Required := by
  refine priced 9999 [(595,p 0x32c98941324e610728839069a3082),(357,p 0x32c98941324e61072883906922082),(238,p 0xc92948f1ce60a1082),(239,p 0x1925290a1082)] ?_
  decide +kernel

theorem step79117 : Forces 13 101 10 [1,0,0,7,0,3,8,5,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step309502 : Forces 13 101 13 [1,9,0,7,0,3,8,5,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step420597 : Forces 13 101 15 [1,9,12,7,0,3,8,5,0,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step420598 : Forces 13 101 15 [1,9,12,7,14,3,8,5,0,0,4,2] [] Required := by
  refine collision 1 3 3 5 21 ?_
  decide +kernel

theorem step420599 : Forces 13 101 15 [1,9,12,7,0,3,8,5,14,0,4,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step420600 : Forces 13 101 15 [1,9,12,7,0,3,8,5,0,14,4,2] [] Required := by
  refine priced 2 [(1,p 0x4c94a0314a)] ?_
  decide +kernel

theorem step381255 : Forces 13 101 14 [1,9,12,7,0,3,8,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step420597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420598⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420599⟩, step420600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309503 : Forces 13 101 13 [1,9,12,7,0,3,8,5,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step381255
  decide +kernel

theorem step309504 : Forces 13 101 13 [1,9,0,7,12,3,8,5,0,0,4,2] [] Required := by
  refine priced 8 [(1,p 0x32c94940949c4a4c34418820c2)] ?_
  decide +kernel

theorem step309505 : Forces 13 101 13 [1,9,0,7,0,3,8,5,12,0,4,2] [] Required := by
  refine priced 10005 [(455,p 0xc98a48c520628e31462649483c618830c2),(454,p 0x32629229481e314824418820c2)] ?_
  decide +kernel

theorem step309506 : Forces 13 101 13 [1,9,0,7,0,3,8,5,0,12,4,2] [] Required := by
  refine collision 5 8 9 11 16 ?_
  decide +kernel

theorem step216683 : Forces 13 101 12 [1,9,0,7,0,3,8,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step309502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309503⟩, True.intro⟩, step309504⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309505⟩, step309506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139520 : Forces 13 101 11 [1,9,0,7,0,3,8,5,0,0,4,2] [] Required := by
  refine advance 5 7 ?_ step216683
  decide +kernel

theorem step79118 : Forces 13 101 10 [1,9,0,7,0,3,8,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step139520
  decide +kernel

theorem step79119 : Forces 13 101 10 [1,0,9,7,0,3,8,5,0,0,4,2] [] Required := by
  refine collision 2 4 5 8 16 ?_
  decide +kernel

theorem step79120 : Forces 13 101 10 [1,0,0,7,9,3,8,5,0,0,4,2] [] Required := by
  refine collision 3 5 5 8 16 ?_
  decide +kernel

theorem step79121 : Forces 13 101 10 [1,0,0,7,0,3,8,5,9,0,4,2] [] Required := by
  refine priced 9998 [(224,p 0x19314918a40c51c628c4c929089e3882),(32,p 0x19314918a40c51c628c4c92906922082),(1026,p 0x3262923c62904922082),(481,p 0xa1082)] ?_
  decide +kernel

theorem step79122 : Forces 13 101 10 [1,0,0,7,0,3,8,5,0,9,4,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step37582 : Forces 13 101 9 [1,0,0,7,0,3,8,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step79117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79118⟩, step79119⟩, True.intro⟩, step79120⟩, True.intro⟩, True.intro⟩, True.intro⟩, step79121⟩, step79122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79123 : Forces 13 101 10 [1,0,0,7,0,3,0,5,8,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step216684 : Forces 13 101 12 [1,9,0,7,0,3,0,5,8,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step309507 : Forces 13 101 13 [1,9,11,7,0,3,0,5,8,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step309508 : Forces 13 101 13 [1,9,11,7,12,3,0,5,8,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730839439c8),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step309509 : Forces 13 101 13 [1,9,11,7,0,3,12,5,8,0,4,2] [] Required := by
  refine collision 0 4 5 9 28 ?_
  decide +kernel

theorem step309510 : Forces 13 101 13 [1,9,11,7,0,3,0,5,8,12,4,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step216685 : Forces 13 101 12 [1,9,11,7,0,3,0,5,8,0,4,2] [] Required := by
  refine splitGap ?_ step309507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309508⟩, True.intro⟩, step309509⟩, True.intro⟩, True.intro⟩, step309510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216686 : Forces 13 101 12 [1,9,0,7,11,3,0,5,8,0,4,2] [] Required := by
  refine priced 84 [(1,p 0xc98a48c520b94730939441c834618830c2),(2,p 0xc98a48c520992730939441c834618830c2),(6,p 0x64c52462904c939841ca34418820c2)] ?_
  decide +kernel

theorem step216687 : Forces 13 101 12 [1,9,0,7,0,3,11,5,8,0,4,2] [] Required := by
  refine priced 10001 [(417,p 0xc98a48c520628e31462649483c618830c2),(416,p 0x32629231482231482c418820c2)] ?_
  decide +kernel

theorem step216688 : Forces 13 101 12 [1,9,0,7,0,3,0,5,8,11,4,2] [] Required := by
  refine priced 9997 [(235,p 0x1528e626414834618830c2),(118,p 0x1524e622394834618830c2),(823,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step139521 : Forces 13 101 11 [1,9,0,7,0,3,0,5,8,0,4,2] [] Required := by
  refine splitGap ?_ step216684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216685⟩, True.intro⟩, step216686⟩, True.intro⟩, step216687⟩, True.intro⟩, True.intro⟩, step216688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79124 : Forces 13 101 10 [1,9,0,7,0,3,0,5,8,0,4,2] [] Required := by
  refine advance 0 2 ?_ step139521
  decide +kernel

theorem step79125 : Forces 13 101 10 [1,0,9,7,0,3,0,5,8,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a41324e622394818a3122082)] ?_
  decide +kernel

theorem step79126 : Forces 13 101 10 [1,0,0,7,9,3,0,5,8,0,4,2] [] Required := by
  refine priced 10003 [(526,p 0x19314918a41324e61272873906962882),(527,p 0xc98a48c52099273093946922082),(526,p 0xa52838a1082)] ?_
  decide +kernel

theorem step79127 : Forces 13 101 10 [1,0,0,7,0,3,9,5,8,0,4,2] [] Required := by
  refine priced 9998 [(224,p 0x19314918a40c51c628c4c929089e3882),(32,p 0x19314918a40c51c628c4c92906922082),(1026,p 0x3262923c62904922082),(481,p 0xa1082)] ?_
  decide +kernel

theorem step79128 : Forces 13 101 10 [1,0,0,7,0,3,0,5,8,9,4,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step37583 : Forces 13 101 9 [1,0,0,7,0,3,0,5,8,0,4,2] [] Required := by
  refine splitGap ?_ step79123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79124⟩, step79125⟩, True.intro⟩, step79126⟩, True.intro⟩, step79127⟩, True.intro⟩, True.intro⟩, step79128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79129 : Forces 13 101 10 [1,0,0,7,0,3,0,5,0,8,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step216689 : Forces 13 101 12 [1,9,0,7,0,3,0,5,0,8,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step381256 : Forces 13 101 14 [1,9,11,7,0,3,0,5,0,8,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step381257 : Forces 13 101 14 [1,9,11,7,13,3,0,5,0,8,4,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step381258 : Forces 13 101 14 [1,9,11,7,0,3,13,5,0,8,4,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step381259 : Forces 13 101 14 [1,9,11,7,0,3,0,5,13,8,4,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step309511 : Forces 13 101 13 [1,9,11,7,0,3,0,5,0,8,4,2] [] Required := by
  refine splitGap ?_ step381256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381257⟩, True.intro⟩, step381258⟩, True.intro⟩, step381259⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216690 : Forces 13 101 12 [1,9,11,7,0,3,0,5,0,8,4,2] [] Required := by
  refine advance 9 11 ?_ step309511
  decide +kernel

theorem step216691 : Forces 13 101 12 [1,9,0,7,11,3,0,5,0,8,4,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step216692 : Forces 13 101 12 [1,9,0,7,0,3,11,5,0,8,4,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step216693 : Forces 13 101 12 [1,9,0,7,0,3,0,5,11,8,4,2] [] Required := by
  refine priced 9997 [(235,p 0x1528e626414834618830c2),(118,p 0x1524e622394834618830c2),(823,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step139522 : Forces 13 101 11 [1,9,0,7,0,3,0,5,0,8,4,2] [] Required := by
  refine splitGap ?_ step216689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216690⟩, True.intro⟩, step216691⟩, True.intro⟩, step216692⟩, True.intro⟩, step216693⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79130 : Forces 13 101 10 [1,9,0,7,0,3,0,5,0,8,4,2] [] Required := by
  refine advance 0 2 ?_ step139522
  decide +kernel

theorem step139523 : Forces 13 101 11 [1,0,9,7,0,3,0,5,0,8,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step381260 : Forces 13 101 14 [1,10,9,7,0,3,0,5,0,8,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step381261 : Forces 13 101 14 [1,10,9,7,13,3,0,5,0,8,4,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step381262 : Forces 13 101 14 [1,10,9,7,0,3,13,5,0,8,4,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step381263 : Forces 13 101 14 [1,10,9,7,0,3,0,5,13,8,4,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step309512 : Forces 13 101 13 [1,10,9,7,0,3,0,5,0,8,4,2] [] Required := by
  refine splitGap ?_ step381260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381261⟩, True.intro⟩, step381262⟩, True.intro⟩, step381263⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216694 : Forces 13 101 12 [1,10,9,7,0,3,0,5,0,8,4,2] [] Required := by
  refine advance 9 11 ?_ step309512
  decide +kernel

theorem step139524 : Forces 13 101 11 [1,10,9,7,0,3,0,5,0,8,4,2] [] Required := by
  refine advance 0 2 ?_ step216694
  decide +kernel

theorem step139525 : Forces 13 101 11 [1,0,9,7,10,3,0,5,0,8,4,2] [] Required := by
  refine priced 10000 [(1111,p 0x32625044839841ca1ce4122082),(1111,p 0x12948f1ce60a1082),(556,p 0xa1082)] ?_
  decide +kernel

theorem step139526 : Forces 13 101 11 [1,0,9,7,0,3,10,5,0,8,4,2] [] Required := by
  refine priced 3335 [(139,p 0x64c4a0624e312626414820a31a3082),(972,p 0x4a5214a50a1082)] ?_
  decide +kernel

theorem step139527 : Forces 13 101 11 [1,0,9,7,0,3,0,5,10,8,4,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step79131 : Forces 13 101 10 [1,0,9,7,0,3,0,5,0,8,4,2] [] Required := by
  refine splitGap ?_ step139523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139524⟩, True.intro⟩, True.intro⟩, step139525⟩, True.intro⟩, step139526⟩, True.intro⟩, step139527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79132 : Forces 13 101 10 [1,0,0,7,9,3,0,5,0,8,4,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step79133 : Forces 13 101 10 [1,0,0,7,0,3,9,5,0,8,4,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step79134 : Forces 13 101 10 [1,0,0,7,0,3,0,5,9,8,4,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step37584 : Forces 13 101 9 [1,0,0,7,0,3,0,5,0,8,4,2] [] Required := by
  refine splitGap ?_ step79129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79130⟩, step79131⟩, True.intro⟩, step79132⟩, True.intro⟩, step79133⟩, True.intro⟩, step79134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16885 : Forces 13 101 8 [1,0,0,7,0,3,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step37578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37579⟩, step37580⟩, True.intro⟩, step37581⟩, True.intro⟩, step37582⟩, True.intro⟩, step37583⟩, step37584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37585 : Forces 13 101 9 [1,0,0,0,7,3,0,5,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc20e51e5962882),(1,p 0x65925282641cc1ce51a4922082),(1,p 0x3299294111ce61638e1882)] ?_
  decide +kernel

theorem step216695 : Forces 13 101 12 [1,8,0,0,7,3,0,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step309513 : Forces 13 101 13 [1,8,11,0,7,3,0,5,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step309514 : Forces 13 101 13 [1,8,11,12,7,3,0,5,0,0,4,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step309515 : Forces 13 101 13 [1,8,11,0,7,3,12,5,0,0,4,2] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step381264 : Forces 13 101 14 [1,8,11,0,7,3,0,5,12,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step381265 : Forces 13 101 14 [1,8,11,13,7,3,0,5,12,0,4,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step420601 : Forces 13 101 15 [1,8,11,0,7,3,13,5,12,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step420602 : Forces 13 101 15 [1,8,11,14,7,3,13,5,12,0,4,2] [] Required := by
  refine collision 1 4 5 9 33 ?_
  decide +kernel

theorem step420603 : Forces 13 101 15 [1,8,11,0,7,3,13,5,12,14,4,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step381266 : Forces 13 101 14 [1,8,11,0,7,3,13,5,12,0,4,2] [] Required := by
  refine splitGap ?_ step420601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420602⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381267 : Forces 13 101 14 [1,8,11,0,7,3,0,5,12,13,4,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step309516 : Forces 13 101 13 [1,8,11,0,7,3,0,5,12,0,4,2] [] Required := by
  refine splitGap ?_ step381264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381265⟩, True.intro⟩, True.intro⟩, step381266⟩, True.intro⟩, True.intro⟩, step381267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381268 : Forces 13 101 14 [1,8,11,0,7,3,0,5,0,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step381269 : Forces 13 101 14 [1,8,11,13,7,3,0,5,0,12,4,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step381270 : Forces 13 101 14 [1,8,11,0,7,3,13,5,0,12,4,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step381271 : Forces 13 101 14 [1,8,11,0,7,3,0,5,13,12,4,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step309517 : Forces 13 101 13 [1,8,11,0,7,3,0,5,0,12,4,2] [] Required := by
  refine splitGap ?_ step381268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381269⟩, True.intro⟩, True.intro⟩, step381270⟩, True.intro⟩, step381271⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216696 : Forces 13 101 12 [1,8,11,0,7,3,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step309513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step309514⟩, True.intro⟩, True.intro⟩, step309515⟩, True.intro⟩, step309516⟩, step309517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309518 : Forces 13 101 13 [1,8,0,11,7,3,0,5,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step309519 : Forces 13 101 13 [1,8,12,11,7,3,0,5,0,0,4,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step309520 : Forces 13 101 13 [1,8,0,11,7,3,12,5,0,0,4,2] [] Required := by
  refine priced 10003 [(667,p 0x65931281293894984a4a34618830c2),(333,p 0xca64a501c318818c2),(1000,p 0x194c94a018c6)] ?_
  decide +kernel

theorem step381272 : Forces 13 101 14 [1,8,0,11,7,3,0,5,12,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step381273 : Forces 13 101 14 [1,8,13,11,7,3,0,5,12,0,4,2] [] Required := by
  refine collision 1 3 3 6 21 ?_
  decide +kernel

theorem step381274 : Forces 13 101 14 [1,8,0,11,7,3,13,5,12,0,4,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step381275 : Forces 13 101 14 [1,8,0,11,7,3,0,5,12,13,4,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step309521 : Forces 13 101 13 [1,8,0,11,7,3,0,5,12,0,4,2] [] Required := by
  refine splitGap ?_ step381272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381273⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381274⟩, True.intro⟩, True.intro⟩, step381275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309522 : Forces 13 101 13 [1,8,0,11,7,3,0,5,0,12,4,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step216697 : Forces 13 101 12 [1,8,0,11,7,3,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step309518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309519⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309520⟩, True.intro⟩, step309521⟩, step309522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216698 : Forces 13 101 12 [1,8,0,0,7,3,11,5,0,0,4,2] [] Required := by
  refine priced 10000 [(238,p 0x1964c4a0624e31261892933c618830c2),(1191,p 0x653252812938d24318818c2),(714,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step309523 : Forces 13 101 13 [1,8,0,0,7,3,0,5,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step381276 : Forces 13 101 14 [1,8,12,0,7,3,0,5,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step381277 : Forces 13 101 14 [1,8,12,13,7,3,0,5,11,0,4,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step381278 : Forces 13 101 14 [1,8,12,0,7,3,13,5,11,0,4,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step420604 : Forces 13 101 15 [1,8,12,0,7,3,0,5,11,13,4,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step420605 : Forces 13 101 15 [1,8,12,14,7,3,0,5,11,13,4,2] [] Required := by
  refine collision 3 6 8 10 24 ?_
  decide +kernel

theorem step420606 : Forces 13 101 15 [1,8,12,0,7,3,14,5,11,13,4,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step381279 : Forces 13 101 14 [1,8,12,0,7,3,0,5,11,13,4,2] [] Required := by
  refine splitGap ?_ step420604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420605⟩, True.intro⟩, True.intro⟩, step420606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309524 : Forces 13 101 13 [1,8,12,0,7,3,0,5,11,0,4,2] [] Required := by
  refine splitGap ?_ step381276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381277⟩, True.intro⟩, True.intro⟩, step381278⟩, True.intro⟩, True.intro⟩, step381279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381280 : Forces 13 101 14 [1,8,0,12,7,3,0,5,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step381281 : Forces 13 101 14 [1,8,13,12,7,3,0,5,11,0,4,2] [] Required := by
  refine collision 0 3 3 6 22 ?_
  decide +kernel

theorem step381282 : Forces 13 101 14 [1,8,0,12,7,3,13,5,11,0,4,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step381283 : Forces 13 101 14 [1,8,0,12,7,3,0,5,11,13,4,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step309525 : Forces 13 101 13 [1,8,0,12,7,3,0,5,11,0,4,2] [] Required := by
  refine splitGap ?_ step381280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381281⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381282⟩, True.intro⟩, True.intro⟩, step381283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381284 : Forces 13 101 14 [1,8,0,0,7,3,12,5,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step381285 : Forces 13 101 14 [1,8,13,0,7,3,12,5,11,0,4,2] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step381286 : Forces 13 101 14 [1,8,0,13,7,3,12,5,11,0,4,2] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step381287 : Forces 13 101 14 [1,8,0,0,7,3,12,5,11,13,4,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step309526 : Forces 13 101 13 [1,8,0,0,7,3,12,5,11,0,4,2] [] Required := by
  refine splitGap ?_ step381284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381285⟩, step381286⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309527 : Forces 13 101 13 [1,8,0,0,7,3,0,5,11,12,4,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step216699 : Forces 13 101 12 [1,8,0,0,7,3,0,5,11,0,4,2] [] Required := by
  refine splitGap ?_ step309523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309524⟩, step309525⟩, True.intro⟩, True.intro⟩, step309526⟩, True.intro⟩, True.intro⟩, step309527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309528 : Forces 13 101 13 [1,8,0,0,7,3,0,5,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step381288 : Forces 13 101 14 [1,8,12,0,7,3,0,5,0,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step381289 : Forces 13 101 14 [1,8,12,13,7,3,0,5,0,11,4,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step381290 : Forces 13 101 14 [1,8,12,0,7,3,13,5,0,11,4,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step420607 : Forces 13 101 15 [1,8,12,0,7,3,0,5,13,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step420608 : Forces 13 101 15 [1,8,12,14,7,3,0,5,13,11,4,2] [] Required := by
  refine collision 3 6 8 10 24 ?_
  decide +kernel

theorem step420609 : Forces 13 101 15 [1,8,12,0,7,3,14,5,13,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step381291 : Forces 13 101 14 [1,8,12,0,7,3,0,5,13,11,4,2] [] Required := by
  refine splitGap ?_ step420607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420608⟩, True.intro⟩, True.intro⟩, step420609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309529 : Forces 13 101 13 [1,8,12,0,7,3,0,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step381288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381289⟩, True.intro⟩, True.intro⟩, step381290⟩, True.intro⟩, step381291⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381292 : Forces 13 101 14 [1,8,0,12,7,3,0,5,0,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step381293 : Forces 13 101 14 [1,8,13,12,7,3,0,5,0,11,4,2] [] Required := by
  refine collision 0 3 3 6 22 ?_
  decide +kernel

theorem step381294 : Forces 13 101 14 [1,8,0,12,7,3,13,5,0,11,4,2] [] Required := by
  refine priced 4 [(1,p 0x264a501c318818c2),(1,p 0x4c94a018c6)] ?_
  decide +kernel

theorem step420610 : Forces 13 101 15 [1,8,0,12,7,3,0,5,13,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step420611 : Forces 13 101 15 [1,8,14,12,7,3,0,5,13,11,4,2] [] Required := by
  refine collision 0 4 7 12 35 ?_
  decide +kernel

theorem step420612 : Forces 13 101 15 [1,8,0,12,7,3,14,5,13,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step381295 : Forces 13 101 14 [1,8,0,12,7,3,0,5,13,11,4,2] [] Required := by
  refine splitGap ?_ step420610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420611⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309530 : Forces 13 101 13 [1,8,0,12,7,3,0,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step381292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381293⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381294⟩, True.intro⟩, step381295⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309531 : Forces 13 101 13 [1,8,0,0,7,3,12,5,0,11,4,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step309532 : Forces 13 101 13 [1,8,0,0,7,3,0,5,12,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step216700 : Forces 13 101 12 [1,8,0,0,7,3,0,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step309528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309529⟩, step309530⟩, True.intro⟩, True.intro⟩, step309531⟩, True.intro⟩, step309532⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139528 : Forces 13 101 11 [1,8,0,0,7,3,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step216695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216696⟩, step216697⟩, True.intro⟩, True.intro⟩, step216698⟩, True.intro⟩, step216699⟩, step216700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79135 : Forces 13 101 10 [1,8,0,0,7,3,0,5,0,0,4,2] [] Required := by
  refine advance 4 6 ?_ step139528
  decide +kernel

theorem step37586 : Forces 13 101 9 [1,8,0,0,7,3,0,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step79135
  decide +kernel

theorem step79136 : Forces 13 101 10 [1,0,8,0,7,3,0,5,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step79137 : Forces 13 101 10 [1,9,8,0,7,3,0,5,0,0,4,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step79138 : Forces 13 101 10 [1,0,8,9,7,3,0,5,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step79139 : Forces 13 101 10 [1,0,8,0,7,3,9,5,0,0,4,2] [] Required := by
  refine priced 10002 [(152,p 0x1964c4a0624e312614929320831e3882),(252,p 0x1964c4a0624e312612929120831a3082),(1263,p 0x32992940910830e1882),(303,p 0x4a5210840a1082)] ?_
  decide +kernel

theorem step79140 : Forces 13 101 10 [1,0,8,0,7,3,0,5,9,0,4,2] [] Required := by
  refine priced 10003 [(526,p 0x19314918a41324e612728f1883162882),(527,p 0x19314918a41324e612728d1883122082),(526,p 0x294a0a1082)] ?_
  decide +kernel

theorem step216701 : Forces 13 101 12 [1,0,8,0,7,3,0,5,0,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step420613 : Forces 13 101 15 [1,11,8,0,7,3,0,5,0,9,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step447267 : Forces 13 101 17 [1,11,8,14,7,3,0,5,0,9,4,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step447268 : Forces 13 101 17 [1,11,8,14,7,3,16,5,0,9,4,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step447269 : Forces 13 101 17 [1,11,8,14,7,3,0,5,16,9,4,2] [] Required := by
  refine collision 2 5 8 11 29 ?_
  decide +kernel

theorem step439498 : Forces 13 101 16 [1,11,8,14,7,3,0,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step447267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447268⟩, True.intro⟩, step447269⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420614 : Forces 13 101 15 [1,11,8,14,7,3,0,5,0,9,4,2] [] Required := by
  refine advance 9 12 ?_ step439498
  decide +kernel

theorem step420615 : Forces 13 101 15 [1,11,8,0,7,3,14,5,0,9,4,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step420616 : Forces 13 101 15 [1,11,8,0,7,3,0,5,14,9,4,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step381296 : Forces 13 101 14 [1,11,8,0,7,3,0,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step420613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420614⟩, True.intro⟩, True.intro⟩, step420615⟩, True.intro⟩, step420616⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309533 : Forces 13 101 13 [1,11,8,0,7,3,0,5,0,9,4,2] [] Required := by
  refine advance 9 11 ?_ step381296
  decide +kernel

theorem step216702 : Forces 13 101 12 [1,11,8,0,7,3,0,5,0,9,4,2] [] Required := by
  refine advance 0 2 ?_ step309533
  decide +kernel

theorem step216703 : Forces 13 101 12 [1,0,8,11,7,3,0,5,0,9,4,2] [] Required := by
  refine priced 10001 [(335,p 0x3262504c939841ca20e41a3082),(439,p 0x1931282649cc20e5122082),(105,p 0x1931282241cc20e5122082),(167,p 0xa92941120e6122082),(460,p 0x992941120e60e1882),(272,p 0xa1082)] ?_
  decide +kernel

theorem step216704 : Forces 13 101 12 [1,0,8,0,7,3,11,5,0,9,4,2] [] Required := by
  refine priced 10001 [(938,p 0xc94940d14830e1882),(937,p 0xb92940d14830e1882),(625,p 0x4a5210840e1882)] ?_
  decide +kernel

theorem step216705 : Forces 13 101 12 [1,0,8,0,7,3,0,5,11,9,4,2] [] Required := by
  refine priced 5 [(1,p 0x1120e60e728d14830e1882)] ?_
  decide +kernel

theorem step139529 : Forces 13 101 11 [1,0,8,0,7,3,0,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step216701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step216702⟩, True.intro⟩, step216703⟩, True.intro⟩, True.intro⟩, step216704⟩, True.intro⟩, step216705⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79141 : Forces 13 101 10 [1,0,8,0,7,3,0,5,0,9,4,2] [] Required := by
  refine advance 4 6 ?_ step139529
  decide +kernel

theorem step37587 : Forces 13 101 9 [1,0,8,0,7,3,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step79136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79137⟩, True.intro⟩, step79138⟩, True.intro⟩, True.intro⟩, step79139⟩, True.intro⟩, step79140⟩, step79141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37588 : Forces 13 101 9 [1,0,0,8,7,3,0,5,0,0,4,2] [] Required := by
  refine priced 9999 [(595,p 0x32c98941324e610728839069a3082),(357,p 0x32c98941324e61072883906922082),(238,p 0xc92948f1ce60a1082),(239,p 0x1925290a1082)] ?_
  decide +kernel

theorem step37589 : Forces 13 101 9 [1,0,0,0,7,3,8,5,0,0,4,2] [] Required := by
  refine priced 100 [(3,p 0x32c98940c49c624c31252a9a24082),(1,p 0xca64a5025271a38e1882),(13,p 0x65325281638e1882),(1,p 0x55325281638a1082)] ?_
  decide +kernel

theorem step37590 : Forces 13 101 9 [1,0,0,0,7,3,0,5,8,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x32629231482649cc24e51e6922082),(1,p 0x294a1238a1082),(1,p 0x38a1082)] ?_
  decide +kernel

theorem step79142 : Forces 13 101 10 [1,0,0,0,7,3,0,5,0,8,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc20e51e5962882),(1,p 0x1925282641cc1ce51a4922082),(1,p 0x99294111ce61638e1882)] ?_
  decide +kernel

theorem step79143 : Forces 13 101 10 [1,9,0,0,7,3,0,5,0,8,4,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step216706 : Forces 13 101 12 [1,0,9,0,7,3,0,5,0,8,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step216707 : Forces 13 101 12 [1,11,9,0,7,3,0,5,0,8,4,2] [] Required := by
  refine collision 0 2 9 11 12 ?_
  decide +kernel

theorem step216708 : Forces 13 101 12 [1,0,9,11,7,3,0,5,0,8,4,2] [] Required := by
  refine priced 10004 [(323,p 0x64c4a0a92730839441c820e31a3082),(645,p 0x3262504c939841ca1ce4162882)] ?_
  decide +kernel

theorem step216709 : Forces 13 101 12 [1,0,9,0,7,3,11,5,0,8,4,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step216710 : Forces 13 101 12 [1,0,9,0,7,3,0,5,11,8,4,2] [] Required := by
  refine priced 5 [(1,p 0x1120e60e728d14830e1882)] ?_
  decide +kernel

theorem step139530 : Forces 13 101 11 [1,0,9,0,7,3,0,5,0,8,4,2] [] Required := by
  refine splitGap ?_ step216706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step216707⟩, True.intro⟩, step216708⟩, True.intro⟩, True.intro⟩, step216709⟩, True.intro⟩, step216710⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79144 : Forces 13 101 10 [1,0,9,0,7,3,0,5,0,8,4,2] [] Required := by
  refine advance 4 6 ?_ step139530
  decide +kernel

theorem step79145 : Forces 13 101 10 [1,0,0,9,7,3,0,5,0,8,4,2] [] Required := by
  refine priced 10001 [(455,p 0xc98941324e61072883906922082),(454,p 0xc98941120e61072873906922082),(455,p 0x12948739c48a1082),(1363,p 0x12948739c38a1082),(455,p 0x739c38a1082)] ?_
  decide +kernel

theorem step79146 : Forces 13 101 10 [1,0,0,0,7,3,9,5,0,8,4,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step79147 : Forces 13 101 10 [1,0,0,0,7,3,0,5,9,8,4,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step37591 : Forces 13 101 9 [1,0,0,0,7,3,0,5,0,8,4,2] [] Required := by
  refine splitGap ?_ step79142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79143⟩, step79144⟩, step79145⟩, True.intro⟩, True.intro⟩, step79146⟩, True.intro⟩, step79147⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16886 : Forces 13 101 8 [1,0,0,0,7,3,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step37585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37586⟩, step37587⟩, step37588⟩, True.intro⟩, True.intro⟩, step37589⟩, True.intro⟩, step37590⟩, step37591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16887 : Forces 13 101 8 [1,0,0,0,0,3,7,5,0,0,4,2] [] Required := by
  refine priced 10007 [(455,p 0x659312818938c4989a289a3082),(757,p 0x194c94a069248e1882),(152,p 0x194c94a069238a1082),(454,p 0x5494a459238a1082),(606,p 0x10840a1082)] ?_
  decide +kernel

end Pure13L101
