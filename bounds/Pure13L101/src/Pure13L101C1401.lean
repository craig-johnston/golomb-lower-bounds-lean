import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39784 : Forces 13 101 9 [1,0,0,5,0,7,0,3,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step143686 : Forces 13 101 11 [1,8,0,5,0,7,0,3,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step221569 : Forces 13 101 12 [1,8,10,5,0,7,0,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step221570 : Forces 13 101 12 [1,8,10,5,11,7,0,3,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step221571 : Forces 13 101 12 [1,8,10,5,0,7,11,3,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step314729 : Forces 13 101 13 [1,8,10,5,0,7,0,3,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step314730 : Forces 13 101 13 [1,8,10,5,12,7,0,3,11,0,4,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step314731 : Forces 13 101 13 [1,8,10,5,0,7,12,3,11,0,4,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step314732 : Forces 13 101 13 [1,8,10,5,0,7,0,3,11,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step221572 : Forces 13 101 12 [1,8,10,5,0,7,0,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step314729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314730⟩, True.intro⟩, step314731⟩, True.intro⟩, True.intro⟩, step314732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221573 : Forces 13 101 12 [1,8,10,5,0,7,0,3,0,11,4,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step143687 : Forces 13 101 11 [1,8,10,5,0,7,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221570⟩, True.intro⟩, step221571⟩, True.intro⟩, step221572⟩, step221573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221574 : Forces 13 101 12 [1,8,0,5,10,7,0,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step221575 : Forces 13 101 12 [1,8,11,5,10,7,0,3,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step221576 : Forces 13 101 12 [1,8,0,5,10,7,11,3,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x32c98940949c4a4c34518828c2)] ?_
  decide +kernel

theorem step221577 : Forces 13 101 12 [1,8,0,5,10,7,0,3,11,0,4,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520a92730839441c834518828c2),(1,p 0xc98a48c520992730839439c834518828c2)] ?_
  decide +kernel

theorem step221578 : Forces 13 101 12 [1,8,0,5,10,7,0,3,0,11,4,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step143688 : Forces 13 101 11 [1,8,0,5,10,7,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221575⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221576⟩, True.intro⟩, step221577⟩, step221578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221579 : Forces 13 101 12 [1,8,0,5,0,7,10,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step221580 : Forces 13 101 12 [1,8,11,5,0,7,10,3,0,0,4,2] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step314733 : Forces 13 101 13 [1,8,0,5,11,7,10,3,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step314734 : Forces 13 101 13 [1,8,12,5,11,7,10,3,0,0,4,2] [] Required := by
  refine collision 1 3 5 8 20 ?_
  decide +kernel

theorem step314735 : Forces 13 101 13 [1,8,0,5,11,7,10,3,12,0,4,2] [] Required := by
  refine priced 49 [(4,p 0xc98a48c520528e34518828c2),(1,p 0x64a52452902c518828c2)] ?_
  decide +kernel

theorem step314736 : Forces 13 101 13 [1,8,0,5,11,7,10,3,0,12,4,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step221581 : Forces 13 101 12 [1,8,0,5,11,7,10,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step314733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314734⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314735⟩, step314736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314737 : Forces 13 101 13 [1,8,0,5,0,7,10,3,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step314738 : Forces 13 101 13 [1,8,12,5,0,7,10,3,11,0,4,2] [] Required := by
  refine collision 1 3 5 8 20 ?_
  decide +kernel

theorem step314739 : Forces 13 101 13 [1,8,0,5,12,7,10,3,11,0,4,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step314740 : Forces 13 101 13 [1,8,0,5,0,7,10,3,11,12,4,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step221582 : Forces 13 101 12 [1,8,0,5,0,7,10,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step314737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314738⟩, True.intro⟩, step314739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221583 : Forces 13 101 12 [1,8,0,5,0,7,10,3,0,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step143689 : Forces 13 101 11 [1,8,0,5,0,7,10,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221580⟩, True.intro⟩, step221581⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221582⟩, step221583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221584 : Forces 13 101 12 [1,8,0,5,0,7,0,3,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step314741 : Forces 13 101 13 [1,8,11,5,0,7,0,3,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step314742 : Forces 13 101 13 [1,8,11,5,12,7,0,3,10,0,4,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step314743 : Forces 13 101 13 [1,8,11,5,0,7,12,3,10,0,4,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step314744 : Forces 13 101 13 [1,8,11,5,0,7,0,3,10,12,4,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step221585 : Forces 13 101 12 [1,8,11,5,0,7,0,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step314741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314742⟩, True.intro⟩, step314743⟩, True.intro⟩, True.intro⟩, step314744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221586 : Forces 13 101 12 [1,8,0,5,11,7,0,3,10,0,4,2] [] Required := by
  refine priced 5000 [(345,p 0xc98a48c520a92730839441c834518828c2),(115,p 0x64c52462904c939841ca34518828c2),(57,p 0x32629231482641cc2c418820c2)] ?_
  decide +kernel

theorem step314745 : Forces 13 101 13 [1,8,0,5,0,7,11,3,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step314746 : Forces 13 101 13 [1,8,12,5,0,7,11,3,10,0,4,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step314747 : Forces 13 101 13 [1,8,0,5,12,7,11,3,10,0,4,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step314748 : Forces 13 101 13 [1,8,0,5,0,7,11,3,10,12,4,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step221587 : Forces 13 101 12 [1,8,0,5,0,7,11,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step314745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314746⟩, True.intro⟩, step314747⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221588 : Forces 13 101 12 [1,8,0,5,0,7,0,3,10,11,4,2] [] Required := by
  refine priced 17 [(1,p 0x1528e622414834518828c2),(1,p 0x1320e61a31482c418820c2)] ?_
  decide +kernel

theorem step143690 : Forces 13 101 11 [1,8,0,5,0,7,0,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step221584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221585⟩, True.intro⟩, step221586⟩, True.intro⟩, step221587⟩, True.intro⟩, True.intro⟩, step221588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221589 : Forces 13 101 12 [1,8,0,5,0,7,0,3,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step221590 : Forces 13 101 12 [1,8,11,5,0,7,0,3,0,10,4,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step221591 : Forces 13 101 12 [1,8,0,5,11,7,0,3,0,10,4,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step221592 : Forces 13 101 12 [1,8,0,5,0,7,11,3,0,10,4,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step221593 : Forces 13 101 12 [1,8,0,5,0,7,0,3,11,10,4,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step143691 : Forces 13 101 11 [1,8,0,5,0,7,0,3,0,10,4,2] [] Required := by
  refine splitGap ?_ step221589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221590⟩, True.intro⟩, step221591⟩, True.intro⟩, step221592⟩, True.intro⟩, step221593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82903 : Forces 13 101 10 [1,8,0,5,0,7,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step143686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143687⟩, True.intro⟩, step143688⟩, True.intro⟩, step143689⟩, True.intro⟩, step143690⟩, step143691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39785 : Forces 13 101 9 [1,8,0,5,0,7,0,3,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step82903
  decide +kernel

theorem step82904 : Forces 13 101 10 [1,0,8,5,0,7,0,3,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step221594 : Forces 13 101 12 [1,9,8,5,0,7,0,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step221595 : Forces 13 101 12 [1,9,8,5,11,7,0,3,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step221596 : Forces 13 101 12 [1,9,8,5,0,7,11,3,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step314749 : Forces 13 101 13 [1,9,8,5,0,7,0,3,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step314750 : Forces 13 101 13 [1,9,8,5,12,7,0,3,11,0,4,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step314751 : Forces 13 101 13 [1,9,8,5,0,7,12,3,11,0,4,2] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step314752 : Forces 13 101 13 [1,9,8,5,0,7,0,3,11,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step221597 : Forces 13 101 12 [1,9,8,5,0,7,0,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step314749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314750⟩, True.intro⟩, step314751⟩, True.intro⟩, True.intro⟩, step314752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221598 : Forces 13 101 12 [1,9,8,5,0,7,0,3,0,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step143692 : Forces 13 101 11 [1,9,8,5,0,7,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221595⟩, True.intro⟩, step221596⟩, True.intro⟩, step221597⟩, step221598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82905 : Forces 13 101 10 [1,9,8,5,0,7,0,3,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step143692
  decide +kernel

theorem step82906 : Forces 13 101 10 [1,0,8,5,9,7,0,3,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step143693 : Forces 13 101 11 [1,0,8,5,0,7,9,3,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step143694 : Forces 13 101 11 [1,10,8,5,0,7,9,3,0,0,4,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step143695 : Forces 13 101 11 [1,0,8,5,10,7,9,3,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step143696 : Forces 13 101 11 [1,0,8,5,0,7,9,3,10,0,4,2] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step143697 : Forces 13 101 11 [1,0,8,5,0,7,9,3,0,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step82907 : Forces 13 101 10 [1,0,8,5,0,7,9,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step143693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143694⟩, True.intro⟩, True.intro⟩, step143695⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143696⟩, step143697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82908 : Forces 13 101 10 [1,0,8,5,0,7,0,3,9,0,4,2] [] Required := by
  refine priced 10001 [(556,p 0x19314918a41324e622394818a3162882),(555,p 0x19314918a41324e61e314818a3122082),(1111,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step82909 : Forces 13 101 10 [1,0,8,5,0,7,0,3,0,9,4,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step39786 : Forces 13 101 9 [1,0,8,5,0,7,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step82904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82905⟩, True.intro⟩, True.intro⟩, step82906⟩, True.intro⟩, step82907⟩, True.intro⟩, step82908⟩, step82909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39787 : Forces 13 101 9 [1,0,0,5,8,7,0,3,0,0,4,2] [] Required := by
  refine priced 42 [(1,p 0x32c98941524e610728839069a3082),(2,p 0x32c98941524e61072883906962882),(1,p 0x32c98941320e61072883906962882)] ?_
  decide +kernel

theorem step82910 : Forces 13 101 10 [1,0,0,5,0,7,8,3,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step314753 : Forces 13 101 13 [1,9,0,5,0,7,8,3,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step385133 : Forces 13 101 14 [1,9,12,5,0,7,8,3,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step385134 : Forces 13 101 14 [1,9,12,5,13,7,8,3,0,0,4,2] [] Required := by
  refine collision 3 5 5 8 18 ?_
  decide +kernel

theorem step422662 : Forces 13 101 15 [1,9,12,5,0,7,8,3,13,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step422663 : Forces 13 101 15 [1,9,12,5,14,7,8,3,13,0,4,2] [] Required := by
  refine collision 2 5 5 9 31 ?_
  decide +kernel

theorem step422664 : Forces 13 101 15 [1,9,12,5,0,7,8,3,13,14,4,2] [] Required := by
  refine collision 5 8 9 11 18 ?_
  decide +kernel

theorem step385135 : Forces 13 101 14 [1,9,12,5,0,7,8,3,13,0,4,2] [] Required := by
  refine splitGap ?_ step422662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422663⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385136 : Forces 13 101 14 [1,9,12,5,0,7,8,3,0,13,4,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step314754 : Forces 13 101 13 [1,9,12,5,0,7,8,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step385133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385134⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385135⟩, step385136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314755 : Forces 13 101 13 [1,9,0,5,12,7,8,3,0,0,4,2] [] Required := by
  refine priced 9998 [(833,p 0x32c98940a49c4a4c34518828c2),(417,p 0xca64a5024318818c2)] ?_
  decide +kernel

theorem step314756 : Forces 13 101 13 [1,9,0,5,0,7,8,3,12,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step314757 : Forces 13 101 13 [1,9,0,5,0,7,8,3,0,12,4,2] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step221599 : Forces 13 101 12 [1,9,0,5,0,7,8,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step314753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314754⟩, True.intro⟩, step314755⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314756⟩, step314757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143698 : Forces 13 101 11 [1,9,0,5,0,7,8,3,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step221599
  decide +kernel

theorem step82911 : Forces 13 101 10 [1,9,0,5,0,7,8,3,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step143698
  decide +kernel

theorem step143699 : Forces 13 101 11 [1,0,9,5,0,7,8,3,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step143700 : Forces 13 101 11 [1,10,9,5,0,7,8,3,0,0,4,2] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step143701 : Forces 13 101 11 [1,0,9,5,10,7,8,3,0,0,4,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step143702 : Forces 13 101 11 [1,0,9,5,0,7,8,3,10,0,4,2] [] Required := by
  refine priced 10005 [(667,p 0xc98a48c520628e314626414820a3162882),(2333,p 0xa1082)] ?_
  decide +kernel

theorem step143703 : Forces 13 101 11 [1,0,9,5,0,7,8,3,0,10,4,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step82912 : Forces 13 101 10 [1,0,9,5,0,7,8,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step143699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143700⟩, True.intro⟩, True.intro⟩, step143701⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143702⟩, step143703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82913 : Forces 13 101 10 [1,0,0,5,9,7,8,3,0,0,4,2] [] Required := by
  refine priced 9999 [(208,p 0x1964c4a0624e312612928949089e3882),(417,p 0xcb2625031271493094947962882),(1458,p 0xa52838a1082),(625,p 0x38a1082)] ?_
  decide +kernel

theorem step82914 : Forces 13 101 10 [1,0,0,5,0,7,8,3,9,0,4,2] [] Required := by
  refine priced 9999 [(208,p 0x19314918a40c51c628c4c929089e3882),(417,p 0x19314918a40c51c528c4c82907962882),(1458,p 0xa52838a1082),(625,p 0x38a1082)] ?_
  decide +kernel

theorem step82915 : Forces 13 101 10 [1,0,0,5,0,7,8,3,0,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step39788 : Forces 13 101 9 [1,0,0,5,0,7,8,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step82910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82911⟩, step82912⟩, True.intro⟩, step82913⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82914⟩, step82915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82916 : Forces 13 101 10 [1,0,0,5,0,7,0,3,8,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step314758 : Forces 13 101 13 [1,9,0,5,0,7,0,3,8,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step385137 : Forces 13 101 14 [1,9,12,5,0,7,0,3,8,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step385138 : Forces 13 101 14 [1,9,12,5,13,7,0,3,8,0,4,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step422665 : Forces 13 101 15 [1,9,12,5,0,7,13,3,8,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step422666 : Forces 13 101 15 [1,9,12,5,14,7,13,3,8,0,4,2] [] Required := by
  refine collision 2 5 5 9 31 ?_
  decide +kernel

theorem step422667 : Forces 13 101 15 [1,9,12,5,0,7,13,3,8,14,4,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step385139 : Forces 13 101 14 [1,9,12,5,0,7,13,3,8,0,4,2] [] Required := by
  refine splitGap ?_ step422665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385140 : Forces 13 101 14 [1,9,12,5,0,7,0,3,8,13,4,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step314759 : Forces 13 101 13 [1,9,12,5,0,7,0,3,8,0,4,2] [] Required := by
  refine splitGap ?_ step385137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385138⟩, True.intro⟩, step385139⟩, True.intro⟩, True.intro⟩, step385140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314760 : Forces 13 101 13 [1,9,0,5,12,7,0,3,8,0,4,2] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730839439c834518828c2),(370,p 0xc98a48c520992730839439c82c418820c2)] ?_
  decide +kernel

theorem step314761 : Forces 13 101 13 [1,9,0,5,0,7,12,3,8,0,4,2] [] Required := by
  refine priced 5002 [(213,p 0x64c5246290294726414834518828c2),(319,p 0x32629231482231482c418820c2)] ?_
  decide +kernel

theorem step314762 : Forces 13 101 13 [1,9,0,5,0,7,0,3,8,12,4,2] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step221600 : Forces 13 101 12 [1,9,0,5,0,7,0,3,8,0,4,2] [] Required := by
  refine splitGap ?_ step314758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314759⟩, True.intro⟩, step314760⟩, True.intro⟩, step314761⟩, True.intro⟩, True.intro⟩, step314762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143704 : Forces 13 101 11 [1,9,0,5,0,7,0,3,8,0,4,2] [] Required := by
  refine advance 7 9 ?_ step221600
  decide +kernel

theorem step82917 : Forces 13 101 10 [1,9,0,5,0,7,0,3,8,0,4,2] [] Required := by
  refine advance 0 2 ?_ step143704
  decide +kernel

theorem step82918 : Forces 13 101 10 [1,0,9,5,0,7,0,3,8,0,4,2] [] Required := by
  refine priced 10001 [(556,p 0x19314918a41324e622394818a3162882),(555,p 0x19314918a41324e61e314818a3122082),(1111,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step82919 : Forces 13 101 10 [1,0,0,5,9,7,0,3,8,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a41324e61072873905962882)] ?_
  decide +kernel

theorem step82920 : Forces 13 101 10 [1,0,0,5,0,7,9,3,8,0,4,2] [] Required := by
  refine priced 9999 [(208,p 0x19314918a40c51c628c4c929089e3882),(417,p 0x19314918a40c51c528c4c82907962882),(1458,p 0xa52838a1082),(625,p 0x38a1082)] ?_
  decide +kernel

theorem step82921 : Forces 13 101 10 [1,0,0,5,0,7,0,3,8,9,4,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step39789 : Forces 13 101 9 [1,0,0,5,0,7,0,3,8,0,4,2] [] Required := by
  refine splitGap ?_ step82916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82917⟩, step82918⟩, True.intro⟩, step82919⟩, True.intro⟩, step82920⟩, True.intro⟩, True.intro⟩, step82921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82922 : Forces 13 101 10 [1,0,0,5,0,7,0,3,0,8,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step221601 : Forces 13 101 12 [1,9,0,5,0,7,0,3,0,8,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step385141 : Forces 13 101 14 [1,9,11,5,0,7,0,3,0,8,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step385142 : Forces 13 101 14 [1,9,11,5,13,7,0,3,0,8,4,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step385143 : Forces 13 101 14 [1,9,11,5,0,7,13,3,0,8,4,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step385144 : Forces 13 101 14 [1,9,11,5,0,7,0,3,13,8,4,2] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step314763 : Forces 13 101 13 [1,9,11,5,0,7,0,3,0,8,4,2] [] Required := by
  refine splitGap ?_ step385141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385142⟩, True.intro⟩, step385143⟩, True.intro⟩, step385144⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221602 : Forces 13 101 12 [1,9,11,5,0,7,0,3,0,8,4,2] [] Required := by
  refine advance 9 11 ?_ step314763
  decide +kernel

theorem step385145 : Forces 13 101 14 [1,9,0,5,11,7,0,3,0,8,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step385146 : Forces 13 101 14 [1,9,13,5,11,7,0,3,0,8,4,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step385147 : Forces 13 101 14 [1,9,0,5,11,7,13,3,0,8,4,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step385148 : Forces 13 101 14 [1,9,0,5,11,7,0,3,13,8,4,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step314764 : Forces 13 101 13 [1,9,0,5,11,7,0,3,0,8,4,2] [] Required := by
  refine splitGap ?_ step385145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385146⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385147⟩, True.intro⟩, step385148⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221603 : Forces 13 101 12 [1,9,0,5,11,7,0,3,0,8,4,2] [] Required := by
  refine advance 9 11 ?_ step314764
  decide +kernel

theorem step221604 : Forces 13 101 12 [1,9,0,5,0,7,11,3,0,8,4,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step221605 : Forces 13 101 12 [1,9,0,5,0,7,0,3,11,8,4,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step143705 : Forces 13 101 11 [1,9,0,5,0,7,0,3,0,8,4,2] [] Required := by
  refine splitGap ?_ step221601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221602⟩, True.intro⟩, step221603⟩, True.intro⟩, step221604⟩, True.intro⟩, step221605⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82923 : Forces 13 101 10 [1,9,0,5,0,7,0,3,0,8,4,2] [] Required := by
  refine advance 0 2 ?_ step143705
  decide +kernel

theorem step82924 : Forces 13 101 10 [1,0,9,5,0,7,0,3,0,8,4,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step82925 : Forces 13 101 10 [1,0,0,5,9,7,0,3,0,8,4,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step82926 : Forces 13 101 10 [1,0,0,5,0,7,9,3,0,8,4,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step82927 : Forces 13 101 10 [1,0,0,5,0,7,0,3,9,8,4,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step39790 : Forces 13 101 9 [1,0,0,5,0,7,0,3,0,8,4,2] [] Required := by
  refine splitGap ?_ step82922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82923⟩, step82924⟩, True.intro⟩, step82925⟩, True.intro⟩, step82926⟩, True.intro⟩, step82927⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17960 : Forces 13 101 8 [1,0,0,5,0,7,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step39784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39785⟩, step39786⟩, True.intro⟩, step39787⟩, True.intro⟩, step39788⟩, True.intro⟩, step39789⟩, step39790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39791 : Forces 13 101 9 [1,0,0,5,0,0,7,3,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65931281293934472905962882),(1,p 0x65925281293913c62904922082),(1,p 0x32992940f34529038e1882)] ?_
  decide +kernel

theorem step221606 : Forces 13 101 12 [1,8,0,5,0,0,7,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step314765 : Forces 13 101 13 [1,8,11,5,0,0,7,3,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step385149 : Forces 13 101 14 [1,8,11,5,12,0,7,3,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step385150 : Forces 13 101 14 [1,8,11,5,12,13,7,3,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step385151 : Forces 13 101 14 [1,8,11,5,12,0,7,3,13,0,4,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step385152 : Forces 13 101 14 [1,8,11,5,12,0,7,3,0,13,4,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step314766 : Forces 13 101 13 [1,8,11,5,12,0,7,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step385149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385150⟩, True.intro⟩, True.intro⟩, step385151⟩, step385152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314767 : Forces 13 101 13 [1,8,11,5,0,12,7,3,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step385153 : Forces 13 101 14 [1,8,11,5,0,0,7,3,12,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step422668 : Forces 13 101 15 [1,8,11,5,13,0,7,3,12,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step422669 : Forces 13 101 15 [1,8,11,5,13,14,7,3,12,0,4,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step422670 : Forces 13 101 15 [1,8,11,5,13,0,7,3,12,14,4,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step385154 : Forces 13 101 14 [1,8,11,5,13,0,7,3,12,0,4,2] [] Required := by
  refine splitGap ?_ step422668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422669⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385155 : Forces 13 101 14 [1,8,11,5,0,13,7,3,12,0,4,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step385156 : Forces 13 101 14 [1,8,11,5,0,0,7,3,12,13,4,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step314768 : Forces 13 101 13 [1,8,11,5,0,0,7,3,12,0,4,2] [] Required := by
  refine splitGap ?_ step385153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385154⟩, step385155⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314769 : Forces 13 101 13 [1,8,11,5,0,0,7,3,0,12,4,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step221607 : Forces 13 101 12 [1,8,11,5,0,0,7,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step314765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314766⟩, step314767⟩, True.intro⟩, True.intro⟩, step314768⟩, step314769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314770 : Forces 13 101 13 [1,8,0,5,11,0,7,3,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step385157 : Forces 13 101 14 [1,8,12,5,11,0,7,3,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step385158 : Forces 13 101 14 [1,8,12,5,11,13,7,3,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step385159 : Forces 13 101 14 [1,8,12,5,11,0,7,3,13,0,4,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step385160 : Forces 13 101 14 [1,8,12,5,11,0,7,3,0,13,4,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step314771 : Forces 13 101 13 [1,8,12,5,11,0,7,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step385157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385158⟩, True.intro⟩, True.intro⟩, step385159⟩, step385160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385161 : Forces 13 101 14 [1,8,0,5,11,12,7,3,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step385162 : Forces 13 101 14 [1,8,13,5,11,12,7,3,0,0,4,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step385163 : Forces 13 101 14 [1,8,0,5,11,12,7,3,13,0,4,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step385164 : Forces 13 101 14 [1,8,0,5,11,12,7,3,0,13,4,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step314772 : Forces 13 101 13 [1,8,0,5,11,12,7,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step385161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385163⟩, step385164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314773 : Forces 13 101 13 [1,8,0,5,11,0,7,3,12,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520628e4c9314418834518828c2),(454,p 0xc98a48c520528e4c831441882c518828c2)] ?_
  decide +kernel

theorem step314774 : Forces 13 101 13 [1,8,0,5,11,0,7,3,0,12,4,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step221608 : Forces 13 101 12 [1,8,0,5,11,0,7,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step314770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314771⟩, True.intro⟩, True.intro⟩, step314772⟩, True.intro⟩, True.intro⟩, step314773⟩, step314774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314775 : Forces 13 101 13 [1,8,0,5,0,11,7,3,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step314776 : Forces 13 101 13 [1,8,12,5,0,11,7,3,0,0,4,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step385165 : Forces 13 101 14 [1,8,0,5,12,11,7,3,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step385166 : Forces 13 101 14 [1,8,13,5,12,11,7,3,0,0,4,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step385167 : Forces 13 101 14 [1,8,0,5,12,11,7,3,13,0,4,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step385168 : Forces 13 101 14 [1,8,0,5,12,11,7,3,0,13,4,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step314777 : Forces 13 101 13 [1,8,0,5,12,11,7,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step385165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385167⟩, step385168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385169 : Forces 13 101 14 [1,8,0,5,0,11,7,3,12,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step385170 : Forces 13 101 14 [1,8,13,5,0,11,7,3,12,0,4,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step385171 : Forces 13 101 14 [1,8,0,5,13,11,7,3,12,0,4,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step385172 : Forces 13 101 14 [1,8,0,5,0,11,7,3,12,13,4,2] [] Required := by
  refine priced 9999 [(769,p 0x2241482c518828c2),(513,p 0x1a294824418820c2)] ?_
  decide +kernel

theorem step314778 : Forces 13 101 13 [1,8,0,5,0,11,7,3,12,0,4,2] [] Required := by
  refine splitGap ?_ step385169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385170⟩, True.intro⟩, step385171⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314779 : Forces 13 101 13 [1,8,0,5,0,11,7,3,0,12,4,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step221609 : Forces 13 101 12 [1,8,0,5,0,11,7,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step314775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314776⟩, True.intro⟩, step314777⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314778⟩, step314779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314780 : Forces 13 101 13 [1,8,0,5,0,0,7,3,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step314781 : Forces 13 101 13 [1,8,12,5,0,0,7,3,11,0,4,2] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step314782 : Forces 13 101 13 [1,8,0,5,12,0,7,3,11,0,4,2] [] Required := by
  refine priced 9997 [(294,p 0xc98a48c520628e4c9314418834518828c2),(294,p 0xc98a48c520628e4c931441882c518828c2),(294,p 0xc98a48c520528e4c931441882c518828c2),(1765,p 0x18c6)] ?_
  decide +kernel

theorem step314783 : Forces 13 101 13 [1,8,0,5,0,12,7,3,11,0,4,2] [] Required := by
  refine priced 12 [(1,p 0x64c5246290314722414834518828c2)] ?_
  decide +kernel

theorem step314784 : Forces 13 101 13 [1,8,0,5,0,0,7,3,11,12,4,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step221610 : Forces 13 101 12 [1,8,0,5,0,0,7,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step314780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314781⟩, True.intro⟩, step314782⟩, step314783⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314785 : Forces 13 101 13 [1,8,0,5,0,0,7,3,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step314786 : Forces 13 101 13 [1,8,12,5,0,0,7,3,0,11,4,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step314787 : Forces 13 101 13 [1,8,0,5,12,0,7,3,0,11,4,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step385173 : Forces 13 101 14 [1,8,0,5,0,12,7,3,0,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step385174 : Forces 13 101 14 [1,8,13,5,0,12,7,3,0,11,4,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step422671 : Forces 13 101 15 [1,8,0,5,13,12,7,3,0,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step422672 : Forces 13 101 15 [1,8,14,5,13,12,7,3,0,11,4,2] [] Required := by
  refine collision 1 3 5 8 22 ?_
  decide +kernel

theorem step422673 : Forces 13 101 15 [1,8,0,5,13,12,7,3,14,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step385175 : Forces 13 101 14 [1,8,0,5,13,12,7,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step422671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385176 : Forces 13 101 14 [1,8,0,5,0,12,7,3,13,11,4,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step314788 : Forces 13 101 13 [1,8,0,5,0,12,7,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step385173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385174⟩, True.intro⟩, step385175⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385176⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314789 : Forces 13 101 13 [1,8,0,5,0,0,7,3,12,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step221611 : Forces 13 101 12 [1,8,0,5,0,0,7,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step314785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314786⟩, True.intro⟩, step314787⟩, step314788⟩, True.intro⟩, True.intro⟩, step314789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143706 : Forces 13 101 11 [1,8,0,5,0,0,7,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221607⟩, True.intro⟩, step221608⟩, step221609⟩, True.intro⟩, True.intro⟩, step221610⟩, step221611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82928 : Forces 13 101 10 [1,8,0,5,0,0,7,3,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step143706
  decide +kernel

theorem step39792 : Forces 13 101 9 [1,8,0,5,0,0,7,3,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step82928
  decide +kernel

theorem step82929 : Forces 13 101 10 [1,0,8,5,0,0,7,3,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step82930 : Forces 13 101 10 [1,9,8,5,0,0,7,3,0,0,4,2] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step82931 : Forces 13 101 10 [1,0,8,5,9,0,7,3,0,0,4,2] [] Required := by
  refine priced 10000 [(714,p 0x1964c4a0524e4c8314418818c3162882),(238,p 0x653252812939118c5122082),(238,p 0x32992940f18c50e1882),(477,p 0xca64a5018c60e1882)] ?_
  decide +kernel

theorem step82932 : Forces 13 101 10 [1,0,8,5,0,9,7,3,0,0,4,2] [] Required := by
  refine priced 10005 [(556,p 0x1964c4a0624e25262241481ca3162882),(555,p 0x653252812938d14a4122082),(278,p 0x32992940d14a40e1882),(278,p 0xca64a5014a50e1882)] ?_
  decide +kernel

theorem step82933 : Forces 13 101 10 [1,0,8,5,0,0,7,3,9,0,4,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a40c51c9a641481ca3162882),(1,p 0x64a52489a294814a3122082),(1,p 0x32529244b14a4122082)] ?_
  decide +kernel

theorem step82934 : Forces 13 101 10 [1,0,8,5,0,0,7,3,0,9,4,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step39793 : Forces 13 101 9 [1,0,8,5,0,0,7,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step82929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82930⟩, True.intro⟩, True.intro⟩, step82931⟩, step82932⟩, True.intro⟩, True.intro⟩, step82933⟩, step82934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39794 : Forces 13 101 9 [1,0,0,5,8,0,7,3,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x32c98940a49c89062883106962882)] ?_
  decide +kernel

theorem step82935 : Forces 13 101 10 [1,0,0,5,0,8,7,3,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step82936 : Forces 13 101 10 [1,9,0,5,0,8,7,3,0,0,4,2] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step221612 : Forces 13 101 12 [1,0,9,5,0,8,7,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step221613 : Forces 13 101 12 [1,11,9,5,0,8,7,3,0,0,4,2] [] Required := by
  refine priced 3 [(1,p 0xca64a5025271a2948)] ?_
  decide +kernel

theorem step221614 : Forces 13 101 12 [1,0,9,5,11,8,7,3,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step221615 : Forces 13 101 12 [1,0,9,5,0,8,7,3,11,0,4,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step221616 : Forces 13 101 12 [1,0,9,5,0,8,7,3,0,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step143707 : Forces 13 101 11 [1,0,9,5,0,8,7,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step221613⟩, True.intro⟩, True.intro⟩, step221614⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221615⟩, step221616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82937 : Forces 13 101 10 [1,0,9,5,0,8,7,3,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step143707
  decide +kernel

theorem step82938 : Forces 13 101 10 [1,0,0,5,9,8,7,3,0,0,4,2] [] Required := by
  refine priced 9999 [(208,p 0x1964c4a0624e312612928949089e3882),(417,p 0xcb2625031271493094947962882),(1458,p 0xa52838a1082),(625,p 0x38a1082)] ?_
  decide +kernel

theorem step82939 : Forces 13 101 10 [1,0,0,5,0,8,7,3,9,0,4,2] [] Required := by
  refine priced 9999 [(208,p 0x19314918a40c51c628c4c929089e3882),(417,p 0x19314918a40c51c528c4c82907962882),(1458,p 0xa52838a1082),(625,p 0x38a1082)] ?_
  decide +kernel

theorem step82940 : Forces 13 101 10 [1,0,0,5,0,8,7,3,0,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step39795 : Forces 13 101 9 [1,0,0,5,0,8,7,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step82935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82936⟩, step82937⟩, True.intro⟩, step82938⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82939⟩, step82940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39796 : Forces 13 101 9 [1,0,0,5,0,0,7,3,8,0,4,2] [] Required := by
  refine priced 9999 [(417,p 0x326292314818a3934c82907962882),(416,p 0x326292314818a3934472905962882),(417,p 0x731838a1082),(1250,p 0x38a1082)] ?_
  decide +kernel

theorem step39797 : Forces 13 101 9 [1,0,0,5,0,0,7,3,0,8,4,2] [] Required := by
  refine priced 9998 [(769,p 0x1931281893934482906962882),(385,p 0xd2c529048a1082),(1154,p 0x631838a1082),(384,p 0x38a1082)] ?_
  decide +kernel

theorem step17961 : Forces 13 101 8 [1,0,0,5,0,0,7,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step39791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39792⟩, step39793⟩, True.intro⟩, step39794⟩, step39795⟩, True.intro⟩, True.intro⟩, step39796⟩, step39797⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
