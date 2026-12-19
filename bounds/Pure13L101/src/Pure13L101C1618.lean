import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step150592 : Forces 13 101 11 [1,7,0,6,9,4,0,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step150593 : Forces 13 101 11 [1,7,10,6,9,4,0,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c8),(1,p 0x196534c839839ca),(1,p 0xca69a239cc)] ?_
  decide +kernel

theorem step229814 : Forces 13 101 12 [1,7,0,6,9,4,10,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step229815 : Forces 13 101 12 [1,7,11,6,9,4,10,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 6 19 ?_
  decide +kernel

theorem step323659 : Forces 13 101 13 [1,7,0,6,9,4,10,11,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step323660 : Forces 13 101 13 [1,7,12,6,9,4,10,11,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step323661 : Forces 13 101 13 [1,7,0,6,9,4,10,11,12,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step323662 : Forces 13 101 13 [1,7,0,6,9,4,10,11,0,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step229816 : Forces 13 101 12 [1,7,0,6,9,4,10,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step323659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323661⟩, step323662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323663 : Forces 13 101 13 [1,7,0,6,9,4,10,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step323664 : Forces 13 101 13 [1,7,12,6,9,4,10,0,11,0,3,2] [] Required := by
  refine collision 1 3 3 6 19 ?_
  decide +kernel

theorem step323665 : Forces 13 101 13 [1,7,0,6,9,4,10,12,11,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step323666 : Forces 13 101 13 [1,7,0,6,9,4,10,0,11,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step229817 : Forces 13 101 12 [1,7,0,6,9,4,10,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step323663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323665⟩, True.intro⟩, step323666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229818 : Forces 13 101 12 [1,7,0,6,9,4,10,0,0,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step150594 : Forces 13 101 11 [1,7,0,6,9,4,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step229814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229815⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229816⟩, step229817⟩, step229818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229819 : Forces 13 101 12 [1,7,0,6,9,4,0,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step229820 : Forces 13 101 12 [1,7,11,6,9,4,0,10,0,0,3,2] [] Required := by
  refine collision 0 3 3 6 19 ?_
  decide +kernel

theorem step229821 : Forces 13 101 12 [1,7,0,6,9,4,11,10,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step323667 : Forces 13 101 13 [1,7,0,6,9,4,0,10,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step323668 : Forces 13 101 13 [1,7,12,6,9,4,0,10,11,0,3,2] [] Required := by
  refine collision 1 3 3 6 19 ?_
  decide +kernel

theorem step426299 : Forces 13 101 15 [1,7,0,6,9,4,12,10,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426300 : Forces 13 101 15 [1,7,14,6,9,4,12,10,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step426301 : Forces 13 101 15 [1,7,0,6,9,4,12,10,11,14,3,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step390696 : Forces 13 101 14 [1,7,0,6,9,4,12,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step426299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323669 : Forces 13 101 13 [1,7,0,6,9,4,12,10,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step390696
  decide +kernel

theorem step323670 : Forces 13 101 13 [1,7,0,6,9,4,0,10,11,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step229822 : Forces 13 101 12 [1,7,0,6,9,4,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step323667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323668⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323669⟩, True.intro⟩, True.intro⟩, step323670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323671 : Forces 13 101 13 [1,7,0,6,9,4,0,10,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step323672 : Forces 13 101 13 [1,7,12,6,9,4,0,10,0,11,3,2] [] Required := by
  refine collision 1 3 3 6 19 ?_
  decide +kernel

theorem step323673 : Forces 13 101 13 [1,7,0,6,9,4,12,10,0,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step450375 : Forces 13 101 18 [1,7,0,6,9,4,0,10,12,11,3,2] [17] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step450376 : Forces 13 101 18 [1,7,17,6,9,4,0,10,12,11,3,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step450377 : Forces 13 101 18 [1,7,0,6,9,4,17,10,12,11,3,2] [] Required := by
  refine collision 3 7 7 11 36 ?_
  decide +kernel

theorem step448642 : Forces 13 101 17 [1,7,0,6,9,4,0,10,12,11,3,2] [] Required := by
  refine splitGap ?_ step450375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450376⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442275 : Forces 13 101 16 [1,7,0,6,9,4,0,10,12,11,3,2] [] Required := by
  refine advance 9 12 ?_ step448642
  decide +kernel

theorem step426302 : Forces 13 101 15 [1,7,0,6,9,4,0,10,12,11,3,2] [] Required := by
  refine advance 3 5 ?_ step442275
  decide +kernel

theorem step390697 : Forces 13 101 14 [1,7,0,6,9,4,0,10,12,11,3,2] [] Required := by
  refine advance 9 11 ?_ step426302
  decide +kernel

theorem step323674 : Forces 13 101 13 [1,7,0,6,9,4,0,10,12,11,3,2] [] Required := by
  refine advance 4 6 ?_ step390697
  decide +kernel

theorem step229823 : Forces 13 101 12 [1,7,0,6,9,4,0,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step323671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323672⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323673⟩, True.intro⟩, step323674⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150595 : Forces 13 101 11 [1,7,0,6,9,4,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step229819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229820⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229821⟩, True.intro⟩, step229822⟩, step229823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229824 : Forces 13 101 12 [1,7,0,6,9,4,0,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step229825 : Forces 13 101 12 [1,7,11,6,9,4,0,0,10,0,3,2] [] Required := by
  refine collision 0 3 3 6 19 ?_
  decide +kernel

theorem step229826 : Forces 13 101 12 [1,7,0,6,9,4,11,0,10,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step323675 : Forces 13 101 13 [1,7,0,6,9,4,0,11,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step323676 : Forces 13 101 13 [1,7,12,6,9,4,0,11,10,0,3,2] [] Required := by
  refine collision 1 3 3 6 19 ?_
  decide +kernel

theorem step426303 : Forces 13 101 15 [1,7,0,6,9,4,12,11,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426304 : Forces 13 101 15 [1,7,14,6,9,4,12,11,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step426305 : Forces 13 101 15 [1,7,0,6,9,4,12,11,10,14,3,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step390698 : Forces 13 101 14 [1,7,0,6,9,4,12,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step426303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323677 : Forces 13 101 13 [1,7,0,6,9,4,12,11,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step390698
  decide +kernel

theorem step323678 : Forces 13 101 13 [1,7,0,6,9,4,0,11,10,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step229827 : Forces 13 101 12 [1,7,0,6,9,4,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step323675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323676⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323677⟩, True.intro⟩, True.intro⟩, step323678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323679 : Forces 13 101 13 [1,7,0,6,9,4,0,0,10,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step323680 : Forces 13 101 13 [1,7,12,6,9,4,0,0,10,11,3,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step323681 : Forces 13 101 13 [1,7,0,6,9,4,12,0,10,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step450378 : Forces 13 101 18 [1,7,0,6,9,4,0,12,10,11,3,2] [17] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step450379 : Forces 13 101 18 [1,7,17,6,9,4,0,12,10,11,3,2] [] Required := by
  refine collision 1 3 8 11 24 ?_
  decide +kernel

theorem step450380 : Forces 13 101 18 [1,7,0,6,9,4,17,12,10,11,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step448643 : Forces 13 101 17 [1,7,0,6,9,4,0,12,10,11,3,2] [] Required := by
  refine splitGap ?_ step450378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450379⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442276 : Forces 13 101 16 [1,7,0,6,9,4,0,12,10,11,3,2] [] Required := by
  refine advance 9 12 ?_ step448643
  decide +kernel

theorem step426306 : Forces 13 101 15 [1,7,0,6,9,4,0,12,10,11,3,2] [] Required := by
  refine advance 3 5 ?_ step442276
  decide +kernel

theorem step390699 : Forces 13 101 14 [1,7,0,6,9,4,0,12,10,11,3,2] [] Required := by
  refine advance 9 11 ?_ step426306
  decide +kernel

theorem step323682 : Forces 13 101 13 [1,7,0,6,9,4,0,12,10,11,3,2] [] Required := by
  refine advance 4 6 ?_ step390699
  decide +kernel

theorem step229828 : Forces 13 101 12 [1,7,0,6,9,4,0,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step323679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323680⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323681⟩, step323682⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150596 : Forces 13 101 11 [1,7,0,6,9,4,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step229824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229825⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229826⟩, step229827⟩, True.intro⟩, step229828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150597 : Forces 13 101 11 [1,7,0,6,9,4,0,0,0,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step88207 : Forces 13 101 10 [1,7,0,6,9,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step150592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150593⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150594⟩, step150595⟩, step150596⟩, step150597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150598 : Forces 13 101 11 [1,7,0,6,0,4,9,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step229829 : Forces 13 101 12 [1,7,10,6,0,4,9,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step229830 : Forces 13 101 12 [1,7,10,6,11,4,9,0,0,0,3,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step229831 : Forces 13 101 12 [1,7,10,6,0,4,9,11,0,0,3,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step323683 : Forces 13 101 13 [1,7,10,6,0,4,9,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step323684 : Forces 13 101 13 [1,7,10,6,12,4,9,0,11,0,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step323685 : Forces 13 101 13 [1,7,10,6,0,4,9,12,11,0,3,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step323686 : Forces 13 101 13 [1,7,10,6,0,4,9,0,11,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step229832 : Forces 13 101 12 [1,7,10,6,0,4,9,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step323683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323684⟩, True.intro⟩, True.intro⟩, step323685⟩, True.intro⟩, step323686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229833 : Forces 13 101 12 [1,7,10,6,0,4,9,0,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step150599 : Forces 13 101 11 [1,7,10,6,0,4,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step229829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229830⟩, True.intro⟩, True.intro⟩, step229831⟩, step229832⟩, step229833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229834 : Forces 13 101 12 [1,7,0,6,10,4,9,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step229835 : Forces 13 101 12 [1,7,11,6,10,4,9,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a),(1,p 0x6594c941c420c),(1,p 0x329a6420e)] ?_
  decide +kernel

theorem step229836 : Forces 13 101 12 [1,7,0,6,10,4,9,11,0,0,3,2] [] Required := by
  refine collision 3 6 6 8 20 ?_
  decide +kernel

theorem step323687 : Forces 13 101 13 [1,7,0,6,10,4,9,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step323688 : Forces 13 101 13 [1,7,12,6,10,4,9,0,11,0,3,2] [] Required := by
  refine collision 0 3 3 6 20 ?_
  decide +kernel

theorem step323689 : Forces 13 101 13 [1,7,0,6,10,4,9,12,11,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step323690 : Forces 13 101 13 [1,7,0,6,10,4,9,0,11,12,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step229837 : Forces 13 101 12 [1,7,0,6,10,4,9,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step323687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323689⟩, True.intro⟩, step323690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229838 : Forces 13 101 12 [1,7,0,6,10,4,9,0,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step150600 : Forces 13 101 11 [1,7,0,6,10,4,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step229834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229836⟩, step229837⟩, step229838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229839 : Forces 13 101 12 [1,7,0,6,0,4,9,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step229840 : Forces 13 101 12 [1,7,11,6,0,4,9,10,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step323691 : Forces 13 101 13 [1,7,0,6,11,4,9,10,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step323692 : Forces 13 101 13 [1,7,12,6,11,4,9,10,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step426307 : Forces 13 101 15 [1,7,0,6,11,4,9,10,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426308 : Forces 13 101 15 [1,7,14,6,11,4,9,10,12,0,3,2] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step426309 : Forces 13 101 15 [1,7,0,6,11,4,9,10,12,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step390700 : Forces 13 101 14 [1,7,0,6,11,4,9,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step426307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426308⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323693 : Forces 13 101 13 [1,7,0,6,11,4,9,10,12,0,3,2] [] Required := by
  refine advance 5 7 ?_ step390700
  decide +kernel

theorem step323694 : Forces 13 101 13 [1,7,0,6,11,4,9,10,0,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step229841 : Forces 13 101 12 [1,7,0,6,11,4,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step323691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323693⟩, step323694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323695 : Forces 13 101 13 [1,7,0,6,0,4,9,10,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step323696 : Forces 13 101 13 [1,7,12,6,0,4,9,10,11,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step426310 : Forces 13 101 15 [1,7,0,6,12,4,9,10,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426311 : Forces 13 101 15 [1,7,14,6,12,4,9,10,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step426312 : Forces 13 101 15 [1,7,0,6,12,4,9,10,11,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step390701 : Forces 13 101 14 [1,7,0,6,12,4,9,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step426310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426311⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323697 : Forces 13 101 13 [1,7,0,6,12,4,9,10,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step390701
  decide +kernel

theorem step323698 : Forces 13 101 13 [1,7,0,6,0,4,9,10,11,12,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step229842 : Forces 13 101 12 [1,7,0,6,0,4,9,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step323695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323696⟩, True.intro⟩, step323697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323699 : Forces 13 101 13 [1,7,0,6,0,4,9,10,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step323700 : Forces 13 101 13 [1,7,12,6,0,4,9,10,0,11,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step323701 : Forces 13 101 13 [1,7,0,6,12,4,9,10,0,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step323702 : Forces 13 101 13 [1,7,0,6,0,4,9,10,12,11,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step229843 : Forces 13 101 12 [1,7,0,6,0,4,9,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step323699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323700⟩, True.intro⟩, step323701⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150601 : Forces 13 101 11 [1,7,0,6,0,4,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step229839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229840⟩, True.intro⟩, step229841⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229842⟩, step229843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229844 : Forces 13 101 12 [1,7,0,6,0,4,9,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step323703 : Forces 13 101 13 [1,7,11,6,0,4,9,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step323704 : Forces 13 101 13 [1,7,11,6,12,4,9,0,10,0,3,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step323705 : Forces 13 101 13 [1,7,11,6,0,4,9,12,10,0,3,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step323706 : Forces 13 101 13 [1,7,11,6,0,4,9,0,10,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step229845 : Forces 13 101 12 [1,7,11,6,0,4,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step323703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323704⟩, True.intro⟩, True.intro⟩, step323705⟩, True.intro⟩, step323706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323707 : Forces 13 101 13 [1,7,0,6,11,4,9,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step323708 : Forces 13 101 13 [1,7,12,6,11,4,9,0,10,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step323709 : Forces 13 101 13 [1,7,0,6,11,4,9,12,10,0,3,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step323710 : Forces 13 101 13 [1,7,0,6,11,4,9,0,10,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step229846 : Forces 13 101 12 [1,7,0,6,11,4,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step323707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323709⟩, True.intro⟩, step323710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323711 : Forces 13 101 13 [1,7,0,6,0,4,9,11,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step323712 : Forces 13 101 13 [1,7,12,6,0,4,9,11,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step426313 : Forces 13 101 15 [1,7,0,6,12,4,9,11,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426314 : Forces 13 101 15 [1,7,14,6,12,4,9,11,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step426315 : Forces 13 101 15 [1,7,0,6,12,4,9,11,10,14,3,2] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step390702 : Forces 13 101 14 [1,7,0,6,12,4,9,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step426313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323713 : Forces 13 101 13 [1,7,0,6,12,4,9,11,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step390702
  decide +kernel

theorem step426316 : Forces 13 101 15 [1,7,0,6,0,4,9,11,10,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step426317 : Forces 13 101 15 [1,7,14,6,0,4,9,11,10,12,3,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step426318 : Forces 13 101 15 [1,7,0,6,14,4,9,11,10,12,3,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step390703 : Forces 13 101 14 [1,7,0,6,0,4,9,11,10,12,3,2] [] Required := by
  refine splitGap ?_ step426316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426317⟩, True.intro⟩, step426318⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323714 : Forces 13 101 13 [1,7,0,6,0,4,9,11,10,12,3,2] [] Required := by
  refine advance 5 7 ?_ step390703
  decide +kernel

theorem step229847 : Forces 13 101 12 [1,7,0,6,0,4,9,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step323711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323712⟩, True.intro⟩, step323713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323715 : Forces 13 101 13 [1,7,0,6,0,4,9,0,10,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step323716 : Forces 13 101 13 [1,7,12,6,0,4,9,0,10,11,3,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step323717 : Forces 13 101 13 [1,7,0,6,12,4,9,0,10,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step323718 : Forces 13 101 13 [1,7,0,6,0,4,9,12,10,11,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step229848 : Forces 13 101 12 [1,7,0,6,0,4,9,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step323715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323716⟩, True.intro⟩, step323717⟩, True.intro⟩, True.intro⟩, step323718⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150602 : Forces 13 101 11 [1,7,0,6,0,4,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step229844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229845⟩, True.intro⟩, step229846⟩, True.intro⟩, True.intro⟩, step229847⟩, True.intro⟩, step229848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150603 : Forces 13 101 11 [1,7,0,6,0,4,9,0,0,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step88208 : Forces 13 101 10 [1,7,0,6,0,4,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step150598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150599⟩, True.intro⟩, step150600⟩, True.intro⟩, True.intro⟩, step150601⟩, step150602⟩, step150603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150604 : Forces 13 101 11 [1,7,0,6,0,4,0,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step229849 : Forces 13 101 12 [1,7,10,6,0,4,0,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step229850 : Forces 13 101 12 [1,7,10,6,11,4,0,9,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step229851 : Forces 13 101 12 [1,7,10,6,0,4,11,9,0,0,3,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step323719 : Forces 13 101 13 [1,7,10,6,0,4,0,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step323720 : Forces 13 101 13 [1,7,10,6,12,4,0,9,11,0,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step323721 : Forces 13 101 13 [1,7,10,6,0,4,12,9,11,0,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step323722 : Forces 13 101 13 [1,7,10,6,0,4,0,9,11,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step229852 : Forces 13 101 12 [1,7,10,6,0,4,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step323719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323720⟩, True.intro⟩, step323721⟩, True.intro⟩, True.intro⟩, step323722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229853 : Forces 13 101 12 [1,7,10,6,0,4,0,9,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step150605 : Forces 13 101 11 [1,7,10,6,0,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step229849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229850⟩, True.intro⟩, step229851⟩, True.intro⟩, step229852⟩, step229853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229854 : Forces 13 101 12 [1,7,0,6,10,4,0,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step229855 : Forces 13 101 12 [1,7,11,6,10,4,0,9,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step229856 : Forces 13 101 12 [1,7,0,6,10,4,11,9,0,0,3,2] [] Required := by
  refine collision 3 6 6 8 20 ?_
  decide +kernel

theorem step229857 : Forces 13 101 12 [1,7,0,6,10,4,0,9,11,0,3,2] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step229858 : Forces 13 101 12 [1,7,0,6,10,4,0,9,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step150606 : Forces 13 101 11 [1,7,0,6,10,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step229854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229855⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229856⟩, True.intro⟩, step229857⟩, step229858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229859 : Forces 13 101 12 [1,7,0,6,0,4,10,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step229860 : Forces 13 101 12 [1,7,11,6,0,4,10,9,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step323723 : Forces 13 101 13 [1,7,0,6,11,4,10,9,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step323724 : Forces 13 101 13 [1,7,12,6,11,4,10,9,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step323725 : Forces 13 101 13 [1,7,0,6,11,4,10,9,12,0,3,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step323726 : Forces 13 101 13 [1,7,0,6,11,4,10,9,0,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step229861 : Forces 13 101 12 [1,7,0,6,11,4,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step323723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323724⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323725⟩, step323726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323727 : Forces 13 101 13 [1,7,0,6,0,4,10,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step323728 : Forces 13 101 13 [1,7,12,6,0,4,10,9,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step390704 : Forces 13 101 14 [1,7,0,6,12,4,10,9,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step390705 : Forces 13 101 14 [1,7,13,6,12,4,10,9,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step390706 : Forces 13 101 14 [1,7,0,6,12,4,10,9,11,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step323729 : Forces 13 101 13 [1,7,0,6,12,4,10,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step390704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323730 : Forces 13 101 13 [1,7,0,6,0,4,10,9,11,12,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step229862 : Forces 13 101 12 [1,7,0,6,0,4,10,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step323727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323728⟩, True.intro⟩, step323729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229863 : Forces 13 101 12 [1,7,0,6,0,4,10,9,0,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step150607 : Forces 13 101 11 [1,7,0,6,0,4,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step229859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229860⟩, True.intro⟩, step229861⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229862⟩, step229863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229864 : Forces 13 101 12 [1,7,0,6,0,4,0,9,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step229865 : Forces 13 101 12 [1,7,11,6,0,4,0,9,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step323731 : Forces 13 101 13 [1,7,0,6,11,4,0,9,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step323732 : Forces 13 101 13 [1,7,12,6,11,4,0,9,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step323733 : Forces 13 101 13 [1,7,0,6,11,4,12,9,10,0,3,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step323734 : Forces 13 101 13 [1,7,0,6,11,4,0,9,10,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step229866 : Forces 13 101 12 [1,7,0,6,11,4,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step323731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323732⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323733⟩, True.intro⟩, True.intro⟩, step323734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323735 : Forces 13 101 13 [1,7,0,6,0,4,11,9,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step323736 : Forces 13 101 13 [1,7,12,6,0,4,11,9,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step390707 : Forces 13 101 14 [1,7,0,6,12,4,11,9,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step390708 : Forces 13 101 14 [1,7,13,6,12,4,11,9,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step390709 : Forces 13 101 14 [1,7,0,6,12,4,11,9,10,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step323737 : Forces 13 101 13 [1,7,0,6,12,4,11,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step390707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323738 : Forces 13 101 13 [1,7,0,6,0,4,11,9,10,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step229867 : Forces 13 101 12 [1,7,0,6,0,4,11,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step323735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323736⟩, True.intro⟩, step323737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323739 : Forces 13 101 13 [1,7,0,6,0,4,0,9,10,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step323740 : Forces 13 101 13 [1,7,12,6,0,4,0,9,10,11,3,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step323741 : Forces 13 101 13 [1,7,0,6,12,4,0,9,10,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step323742 : Forces 13 101 13 [1,7,0,6,0,4,12,9,10,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step229868 : Forces 13 101 12 [1,7,0,6,0,4,0,9,10,11,3,2] [] Required := by
  refine splitGap ?_ step323739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323740⟩, True.intro⟩, step323741⟩, True.intro⟩, step323742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150608 : Forces 13 101 11 [1,7,0,6,0,4,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step229864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229865⟩, True.intro⟩, step229866⟩, True.intro⟩, step229867⟩, True.intro⟩, True.intro⟩, step229868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229869 : Forces 13 101 12 [1,7,0,6,0,4,0,9,0,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step229870 : Forces 13 101 12 [1,7,11,6,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 4 [(1,p 0xb92941120e61a3148)] ?_
  decide +kernel

theorem step229871 : Forces 13 101 12 [1,7,0,6,11,4,0,9,0,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step229872 : Forces 13 101 12 [1,7,0,6,0,4,11,9,0,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step323743 : Forces 13 101 13 [1,7,0,6,0,4,0,9,11,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step323744 : Forces 13 101 13 [1,7,12,6,0,4,0,9,11,10,3,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step426319 : Forces 13 101 15 [1,7,0,6,12,4,0,9,11,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step426320 : Forces 13 101 15 [1,7,14,6,12,4,0,9,11,10,3,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step426321 : Forces 13 101 15 [1,7,0,6,12,4,14,9,11,10,3,2] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step390710 : Forces 13 101 14 [1,7,0,6,12,4,0,9,11,10,3,2] [] Required := by
  refine splitGap ?_ step426319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426320⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323745 : Forces 13 101 13 [1,7,0,6,12,4,0,9,11,10,3,2] [] Required := by
  refine advance 9 11 ?_ step390710
  decide +kernel

theorem step323746 : Forces 13 101 13 [1,7,0,6,0,4,12,9,11,10,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step229873 : Forces 13 101 12 [1,7,0,6,0,4,0,9,11,10,3,2] [] Required := by
  refine splitGap ?_ step323743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323744⟩, True.intro⟩, step323745⟩, True.intro⟩, step323746⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150609 : Forces 13 101 11 [1,7,0,6,0,4,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step229869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229870⟩, True.intro⟩, step229871⟩, True.intro⟩, step229872⟩, True.intro⟩, step229873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88209 : Forces 13 101 10 [1,7,0,6,0,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step150604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150605⟩, True.intro⟩, step150606⟩, True.intro⟩, step150607⟩, True.intro⟩, step150608⟩, step150609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150610 : Forces 13 101 11 [1,7,0,6,0,4,0,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step229874 : Forces 13 101 12 [1,7,10,6,0,4,0,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step229875 : Forces 13 101 12 [1,7,10,6,11,4,0,0,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step323747 : Forces 13 101 13 [1,7,10,6,0,4,11,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step323748 : Forces 13 101 13 [1,7,10,6,12,4,11,0,9,0,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step323749 : Forces 13 101 13 [1,7,10,6,0,4,11,12,9,0,3,2] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step323750 : Forces 13 101 13 [1,7,10,6,0,4,11,0,9,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step229876 : Forces 13 101 12 [1,7,10,6,0,4,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step323747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323748⟩, True.intro⟩, True.intro⟩, step323749⟩, True.intro⟩, step323750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323751 : Forces 13 101 13 [1,7,10,6,0,4,0,11,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step323752 : Forces 13 101 13 [1,7,10,6,12,4,0,11,9,0,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step323753 : Forces 13 101 13 [1,7,10,6,0,4,12,11,9,0,3,2] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step323754 : Forces 13 101 13 [1,7,10,6,0,4,0,11,9,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step229877 : Forces 13 101 12 [1,7,10,6,0,4,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step323751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323752⟩, True.intro⟩, step323753⟩, True.intro⟩, True.intro⟩, step323754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229878 : Forces 13 101 12 [1,7,10,6,0,4,0,0,9,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step150611 : Forces 13 101 11 [1,7,10,6,0,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step229874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229875⟩, True.intro⟩, step229876⟩, step229877⟩, True.intro⟩, step229878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229879 : Forces 13 101 12 [1,7,0,6,10,4,0,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step229880 : Forces 13 101 12 [1,7,11,6,10,4,0,0,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step323755 : Forces 13 101 13 [1,7,0,6,10,4,11,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step323756 : Forces 13 101 13 [1,7,12,6,10,4,11,0,9,0,3,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step390711 : Forces 13 101 14 [1,7,0,6,10,4,11,12,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step390712 : Forces 13 101 14 [1,7,13,6,10,4,11,12,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step390713 : Forces 13 101 14 [1,7,0,6,10,4,11,12,9,13,3,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step323757 : Forces 13 101 13 [1,7,0,6,10,4,11,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step390711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323758 : Forces 13 101 13 [1,7,0,6,10,4,11,0,9,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step229881 : Forces 13 101 12 [1,7,0,6,10,4,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step323755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323757⟩, True.intro⟩, step323758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229882 : Forces 13 101 12 [1,7,0,6,10,4,0,11,9,0,3,2] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step229883 : Forces 13 101 12 [1,7,0,6,10,4,0,0,9,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step150612 : Forces 13 101 11 [1,7,0,6,10,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step229879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229880⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229881⟩, step229882⟩, True.intro⟩, step229883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229884 : Forces 13 101 12 [1,7,0,6,0,4,10,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step323759 : Forces 13 101 13 [1,7,11,6,0,4,10,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step323760 : Forces 13 101 13 [1,7,11,6,12,4,10,0,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step390714 : Forces 13 101 14 [1,7,11,6,0,4,10,12,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step390715 : Forces 13 101 14 [1,7,11,6,13,4,10,12,9,0,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step390716 : Forces 13 101 14 [1,7,11,6,0,4,10,12,9,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step323761 : Forces 13 101 13 [1,7,11,6,0,4,10,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step390714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323762 : Forces 13 101 13 [1,7,11,6,0,4,10,0,9,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step229885 : Forces 13 101 12 [1,7,11,6,0,4,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step323759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323760⟩, True.intro⟩, True.intro⟩, step323761⟩, True.intro⟩, step323762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323763 : Forces 13 101 13 [1,7,0,6,11,4,10,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step323764 : Forces 13 101 13 [1,7,12,6,11,4,10,0,9,0,3,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step323765 : Forces 13 101 13 [1,7,0,6,11,4,10,12,9,0,3,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step323766 : Forces 13 101 13 [1,7,0,6,11,4,10,0,9,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step229886 : Forces 13 101 12 [1,7,0,6,11,4,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step323763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323765⟩, True.intro⟩, step323766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323767 : Forces 13 101 13 [1,7,0,6,0,4,10,11,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step323768 : Forces 13 101 13 [1,7,12,6,0,4,10,11,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step390717 : Forces 13 101 14 [1,7,0,6,12,4,10,11,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step390718 : Forces 13 101 14 [1,7,13,6,12,4,10,11,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step390719 : Forces 13 101 14 [1,7,0,6,12,4,10,11,9,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step323769 : Forces 13 101 13 [1,7,0,6,12,4,10,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step390717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390718⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323770 : Forces 13 101 13 [1,7,0,6,0,4,10,11,9,12,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step229887 : Forces 13 101 12 [1,7,0,6,0,4,10,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step323767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323768⟩, True.intro⟩, step323769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229888 : Forces 13 101 12 [1,7,0,6,0,4,10,0,9,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step150613 : Forces 13 101 11 [1,7,0,6,0,4,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step229884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229885⟩, True.intro⟩, step229886⟩, True.intro⟩, True.intro⟩, step229887⟩, True.intro⟩, step229888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229889 : Forces 13 101 12 [1,7,0,6,0,4,0,10,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step229890 : Forces 13 101 12 [1,7,11,6,0,4,0,10,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step323771 : Forces 13 101 13 [1,7,0,6,11,4,0,10,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step323772 : Forces 13 101 13 [1,7,12,6,11,4,0,10,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step390720 : Forces 13 101 14 [1,7,0,6,11,4,12,10,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step390721 : Forces 13 101 14 [1,7,13,6,11,4,12,10,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step390722 : Forces 13 101 14 [1,7,0,6,11,4,12,10,9,13,3,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step323773 : Forces 13 101 13 [1,7,0,6,11,4,12,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step390720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323774 : Forces 13 101 13 [1,7,0,6,11,4,0,10,9,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step229891 : Forces 13 101 12 [1,7,0,6,11,4,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step323771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323772⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323773⟩, True.intro⟩, True.intro⟩, step323774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323775 : Forces 13 101 13 [1,7,0,6,0,4,11,10,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step323776 : Forces 13 101 13 [1,7,12,6,0,4,11,10,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step390723 : Forces 13 101 14 [1,7,0,6,12,4,11,10,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step390724 : Forces 13 101 14 [1,7,13,6,12,4,11,10,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step390725 : Forces 13 101 14 [1,7,0,6,12,4,11,10,9,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step323777 : Forces 13 101 13 [1,7,0,6,12,4,11,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step390723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390724⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323778 : Forces 13 101 13 [1,7,0,6,0,4,11,10,9,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step229892 : Forces 13 101 12 [1,7,0,6,0,4,11,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step323775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323776⟩, True.intro⟩, step323777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323779 : Forces 13 101 13 [1,7,0,6,0,4,0,10,9,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step323780 : Forces 13 101 13 [1,7,12,6,0,4,0,10,9,11,3,2] [] Required := by
  refine collision 1 4 8 12 25 ?_
  decide +kernel

theorem step323781 : Forces 13 101 13 [1,7,0,6,12,4,0,10,9,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step323782 : Forces 13 101 13 [1,7,0,6,0,4,12,10,9,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step229893 : Forces 13 101 12 [1,7,0,6,0,4,0,10,9,11,3,2] [] Required := by
  refine splitGap ?_ step323779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323780⟩, True.intro⟩, step323781⟩, True.intro⟩, step323782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150614 : Forces 13 101 11 [1,7,0,6,0,4,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step229889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229890⟩, True.intro⟩, step229891⟩, True.intro⟩, step229892⟩, True.intro⟩, True.intro⟩, step229893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229894 : Forces 13 101 12 [1,7,0,6,0,4,0,0,9,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step229895 : Forces 13 101 12 [1,7,11,6,0,4,0,0,9,10,3,2] [] Required := by
  refine collision 1 4 8 12 24 ?_
  decide +kernel

theorem step229896 : Forces 13 101 12 [1,7,0,6,11,4,0,0,9,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step229897 : Forces 13 101 12 [1,7,0,6,0,4,11,0,9,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step323783 : Forces 13 101 13 [1,7,0,6,0,4,0,11,9,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step323784 : Forces 13 101 13 [1,7,12,6,0,4,0,11,9,10,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step323785 : Forces 13 101 13 [1,7,0,6,12,4,0,11,9,10,3,2] [] Required := by
  refine collision 3 6 8 11 22 ?_
  decide +kernel

theorem step323786 : Forces 13 101 13 [1,7,0,6,0,4,12,11,9,10,3,2] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step229898 : Forces 13 101 12 [1,7,0,6,0,4,0,11,9,10,3,2] [] Required := by
  refine splitGap ?_ step323783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323784⟩, True.intro⟩, step323785⟩, True.intro⟩, step323786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150615 : Forces 13 101 11 [1,7,0,6,0,4,0,0,9,10,3,2] [] Required := by
  refine splitGap ?_ step229894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229895⟩, True.intro⟩, step229896⟩, True.intro⟩, step229897⟩, step229898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88210 : Forces 13 101 10 [1,7,0,6,0,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step150610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150611⟩, True.intro⟩, step150612⟩, True.intro⟩, step150613⟩, step150614⟩, True.intro⟩, step150615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150616 : Forces 13 101 11 [1,7,0,6,0,4,0,0,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step150617 : Forces 13 101 11 [1,7,10,6,0,4,0,0,0,9,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x194d120e61a3148),(1666,p 0x4d13c7398314a)] ?_
  decide +kernel

theorem step150618 : Forces 13 101 11 [1,7,0,6,10,4,0,0,0,9,3,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step150619 : Forces 13 101 11 [1,7,0,6,0,4,10,0,0,9,3,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step229899 : Forces 13 101 12 [1,7,0,6,0,4,0,10,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step229900 : Forces 13 101 12 [1,7,11,6,0,4,0,10,0,9,3,2] [] Required := by
  refine priced 10001 [(1667,p 0xc92941120e61a3148),(1666,p 0x4a523c7398314a)] ?_
  decide +kernel

theorem step390726 : Forces 13 101 14 [1,7,0,6,11,4,0,10,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step390727 : Forces 13 101 14 [1,7,13,6,11,4,0,10,0,9,3,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step390728 : Forces 13 101 14 [1,7,0,6,11,4,13,10,0,9,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step448644 : Forces 13 101 17 [1,7,0,6,11,4,0,10,13,9,3,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step448645 : Forces 13 101 17 [1,7,16,6,11,4,0,10,13,9,3,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step448646 : Forces 13 101 17 [1,7,0,6,11,4,16,10,13,9,3,2] [] Required := by
  refine collision 3 7 7 12 37 ?_
  decide +kernel

theorem step442277 : Forces 13 101 16 [1,7,0,6,11,4,0,10,13,9,3,2] [] Required := by
  refine splitGap ?_ step448644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448645⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426322 : Forces 13 101 15 [1,7,0,6,11,4,0,10,13,9,3,2] [] Required := by
  refine advance 4 6 ?_ step442277
  decide +kernel

theorem step390729 : Forces 13 101 14 [1,7,0,6,11,4,0,10,13,9,3,2] [] Required := by
  refine advance 9 12 ?_ step426322
  decide +kernel

theorem step323787 : Forces 13 101 13 [1,7,0,6,11,4,0,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step390726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390727⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390728⟩, True.intro⟩, step390729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229901 : Forces 13 101 12 [1,7,0,6,11,4,0,10,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step323787
  decide +kernel

theorem step390730 : Forces 13 101 14 [1,7,0,6,0,4,11,10,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step390731 : Forces 13 101 14 [1,7,13,6,0,4,11,10,0,9,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step448647 : Forces 13 101 17 [1,7,0,6,13,4,11,10,0,9,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448648 : Forces 13 101 17 [1,7,16,6,13,4,11,10,0,9,3,2] [] Required := by
  refine collision 1 3 3 6 23 ?_
  decide +kernel

theorem step448649 : Forces 13 101 17 [1,7,0,6,13,4,11,10,16,9,3,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step442278 : Forces 13 101 16 [1,7,0,6,13,4,11,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step448647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448648⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426323 : Forces 13 101 15 [1,7,0,6,13,4,11,10,0,9,3,2] [] Required := by
  refine advance 5 7 ?_ step442278
  decide +kernel

theorem step390732 : Forces 13 101 14 [1,7,0,6,13,4,11,10,0,9,3,2] [] Required := by
  refine advance 9 12 ?_ step426323
  decide +kernel

theorem step390733 : Forces 13 101 14 [1,7,0,6,0,4,11,10,13,9,3,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step323788 : Forces 13 101 13 [1,7,0,6,0,4,11,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step390730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390731⟩, True.intro⟩, step390732⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390733⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229902 : Forces 13 101 12 [1,7,0,6,0,4,11,10,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step323788
  decide +kernel

theorem step390734 : Forces 13 101 14 [1,7,0,6,0,4,0,10,11,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step390735 : Forces 13 101 14 [1,7,13,6,0,4,0,10,11,9,3,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step390736 : Forces 13 101 14 [1,7,0,6,13,4,0,10,11,9,3,2] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step390737 : Forces 13 101 14 [1,7,0,6,0,4,13,10,11,9,3,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step323789 : Forces 13 101 13 [1,7,0,6,0,4,0,10,11,9,3,2] [] Required := by
  refine splitGap ?_ step390734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390735⟩, True.intro⟩, step390736⟩, True.intro⟩, step390737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229903 : Forces 13 101 12 [1,7,0,6,0,4,0,10,11,9,3,2] [] Required := by
  refine advance 9 11 ?_ step323789
  decide +kernel

theorem step150620 : Forces 13 101 11 [1,7,0,6,0,4,0,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step229899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229900⟩, True.intro⟩, step229901⟩, True.intro⟩, step229902⟩, True.intro⟩, step229903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229904 : Forces 13 101 12 [1,7,0,6,0,4,0,0,10,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step229905 : Forces 13 101 12 [1,7,11,6,0,4,0,0,10,9,3,2] [] Required := by
  refine collision 1 4 8 12 24 ?_
  decide +kernel

theorem step229906 : Forces 13 101 12 [1,7,0,6,11,4,0,0,10,9,3,2] [] Required := by
  refine priced 2 [(1,p 0x133c739820c6)] ?_
  decide +kernel

theorem step390738 : Forces 13 101 14 [1,7,0,6,0,4,11,0,10,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step390739 : Forces 13 101 14 [1,7,13,6,0,4,11,0,10,9,3,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step390740 : Forces 13 101 14 [1,7,0,6,13,4,11,0,10,9,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step390741 : Forces 13 101 14 [1,7,0,6,0,4,11,13,10,9,3,2] [] Required := by
  refine collision 6 8 8 12 24 ?_
  decide +kernel

theorem step323790 : Forces 13 101 13 [1,7,0,6,0,4,11,0,10,9,3,2] [] Required := by
  refine splitGap ?_ step390738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390739⟩, True.intro⟩, step390740⟩, True.intro⟩, True.intro⟩, step390741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229907 : Forces 13 101 12 [1,7,0,6,0,4,11,0,10,9,3,2] [] Required := by
  refine advance 9 11 ?_ step323790
  decide +kernel

theorem step390742 : Forces 13 101 14 [1,7,0,6,0,4,0,11,10,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step390743 : Forces 13 101 14 [1,7,13,6,0,4,0,11,10,9,3,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step390744 : Forces 13 101 14 [1,7,0,6,13,4,0,11,10,9,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step390745 : Forces 13 101 14 [1,7,0,6,0,4,13,11,10,9,3,2] [] Required := by
  refine collision 6 8 8 12 24 ?_
  decide +kernel

theorem step323791 : Forces 13 101 13 [1,7,0,6,0,4,0,11,10,9,3,2] [] Required := by
  refine splitGap ?_ step390742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390743⟩, True.intro⟩, step390744⟩, True.intro⟩, step390745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229908 : Forces 13 101 12 [1,7,0,6,0,4,0,11,10,9,3,2] [] Required := by
  refine advance 9 11 ?_ step323791
  decide +kernel

theorem step150621 : Forces 13 101 11 [1,7,0,6,0,4,0,0,10,9,3,2] [] Required := by
  refine splitGap ?_ step229904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229905⟩, True.intro⟩, step229906⟩, True.intro⟩, step229907⟩, step229908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88211 : Forces 13 101 10 [1,7,0,6,0,4,0,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step150616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150617⟩, True.intro⟩, step150618⟩, True.intro⟩, step150619⟩, step150620⟩, step150621⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
