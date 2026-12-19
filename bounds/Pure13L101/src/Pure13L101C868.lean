import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step69394 : Forces 13 101 10 [1,3,0,0,0,5,0,0,7,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step126428 : Forces 13 101 11 [1,3,9,0,0,5,0,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step200590 : Forces 13 101 12 [1,3,9,10,0,5,0,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step200591 : Forces 13 101 12 [1,3,9,10,11,5,0,0,7,0,6,2] [] Required := by
  refine priced 10002 [(714,p 0xc98a4974c939839ca),(715,p 0xc98a4934c839839ca),(714,p 0x2239ce)] ?_
  decide +kernel

theorem step414560 : Forces 13 101 15 [1,3,9,10,0,5,11,0,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step414561 : Forces 13 101 15 [1,3,9,10,14,5,11,0,7,0,6,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step436561 : Forces 13 101 16 [1,3,9,10,0,5,11,14,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step436562 : Forces 13 101 16 [1,3,9,10,15,5,11,14,7,0,6,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step436563 : Forces 13 101 16 [1,3,9,10,0,5,11,14,7,15,6,2] [] Required := by
  refine collision 0 4 9 12 23 ?_
  decide +kernel

theorem step414562 : Forces 13 101 15 [1,3,9,10,0,5,11,14,7,0,6,2] [] Required := by
  refine splitGap ?_ step436561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414563 : Forces 13 101 15 [1,3,9,10,0,5,11,0,7,14,6,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step369985 : Forces 13 101 14 [1,3,9,10,0,5,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step414560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414561⟩, True.intro⟩, True.intro⟩, step414562⟩, True.intro⟩, step414563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290723 : Forces 13 101 13 [1,3,9,10,0,5,11,0,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step369985
  decide +kernel

theorem step200592 : Forces 13 101 12 [1,3,9,10,0,5,11,0,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step290723
  decide +kernel

theorem step414564 : Forces 13 101 15 [1,3,9,10,0,5,0,11,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step414565 : Forces 13 101 15 [1,3,9,10,14,5,0,11,7,0,6,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step414566 : Forces 13 101 15 [1,3,9,10,0,5,14,11,7,0,6,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step414567 : Forces 13 101 15 [1,3,9,10,0,5,0,11,7,14,6,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step369986 : Forces 13 101 14 [1,3,9,10,0,5,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step414564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414565⟩, True.intro⟩, step414566⟩, True.intro⟩, True.intro⟩, step414567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290724 : Forces 13 101 13 [1,3,9,10,0,5,0,11,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step369986
  decide +kernel

theorem step200593 : Forces 13 101 12 [1,3,9,10,0,5,0,11,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step290724
  decide +kernel

theorem step200594 : Forces 13 101 12 [1,3,9,10,0,5,0,0,7,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step126429 : Forces 13 101 11 [1,3,9,10,0,5,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step200590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200591⟩, True.intro⟩, step200592⟩, step200593⟩, True.intro⟩, step200594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126430 : Forces 13 101 11 [1,3,9,0,10,5,0,0,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x529444739c2108)] ?_
  decide +kernel

theorem step126431 : Forces 13 101 11 [1,3,9,0,0,5,10,0,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step200595 : Forces 13 101 12 [1,3,9,0,0,5,0,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step414568 : Forces 13 101 15 [1,3,9,11,0,5,0,10,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step436564 : Forces 13 101 16 [1,3,9,11,14,5,0,10,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step436565 : Forces 13 101 16 [1,3,9,11,14,5,15,10,7,0,6,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step436566 : Forces 13 101 16 [1,3,9,11,14,5,0,10,7,15,6,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step414569 : Forces 13 101 15 [1,3,9,11,14,5,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step436564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436565⟩, True.intro⟩, True.intro⟩, step436566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414570 : Forces 13 101 15 [1,3,9,11,0,5,14,10,7,0,6,2] [] Required := by
  refine collision 0 4 6 8 24 ?_
  decide +kernel

theorem step414571 : Forces 13 101 15 [1,3,9,11,0,5,0,10,7,14,6,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step369987 : Forces 13 101 14 [1,3,9,11,0,5,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step414568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414569⟩, True.intro⟩, step414570⟩, True.intro⟩, True.intro⟩, step414571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290725 : Forces 13 101 13 [1,3,9,11,0,5,0,10,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step369987
  decide +kernel

theorem step200596 : Forces 13 101 12 [1,3,9,11,0,5,0,10,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step290725
  decide +kernel

theorem step200597 : Forces 13 101 12 [1,3,9,0,11,5,0,10,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step200598 : Forces 13 101 12 [1,3,9,0,0,5,11,10,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step200599 : Forces 13 101 12 [1,3,9,0,0,5,0,10,7,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step126432 : Forces 13 101 11 [1,3,9,0,0,5,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step200595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step200596⟩, step200597⟩, True.intro⟩, step200598⟩, True.intro⟩, True.intro⟩, step200599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126433 : Forces 13 101 11 [1,3,9,0,0,5,0,0,7,10,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x5511ce61a58841842082102),(2857,p 0x44f1ce61a2108)] ?_
  decide +kernel

theorem step69395 : Forces 13 101 10 [1,3,9,0,0,5,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step126428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126429⟩, step126430⟩, True.intro⟩, step126431⟩, step126432⟩, True.intro⟩, step126433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126434 : Forces 13 101 11 [1,3,0,9,0,5,0,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step200600 : Forces 13 101 12 [1,3,10,9,0,5,0,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step200601 : Forces 13 101 12 [1,3,10,9,11,5,0,0,7,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step290726 : Forces 13 101 13 [1,3,10,9,0,5,11,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step290727 : Forces 13 101 13 [1,3,10,9,12,5,11,0,7,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step290728 : Forces 13 101 13 [1,3,10,9,0,5,11,12,7,0,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step290729 : Forces 13 101 13 [1,3,10,9,0,5,11,0,7,12,6,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step200602 : Forces 13 101 12 [1,3,10,9,0,5,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step290726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290727⟩, True.intro⟩, True.intro⟩, step290728⟩, True.intro⟩, step290729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290730 : Forces 13 101 13 [1,3,10,9,0,5,0,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step290731 : Forces 13 101 13 [1,3,10,9,12,5,0,11,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step290732 : Forces 13 101 13 [1,3,10,9,0,5,12,11,7,0,6,2] [] Required := by
  refine collision 0 4 6 8 23 ?_
  decide +kernel

theorem step290733 : Forces 13 101 13 [1,3,10,9,0,5,0,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step200603 : Forces 13 101 12 [1,3,10,9,0,5,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step290730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290731⟩, True.intro⟩, step290732⟩, True.intro⟩, True.intro⟩, step290733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200604 : Forces 13 101 12 [1,3,10,9,0,5,0,0,7,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step126435 : Forces 13 101 11 [1,3,10,9,0,5,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step200600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200601⟩, True.intro⟩, step200602⟩, step200603⟩, True.intro⟩, step200604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200605 : Forces 13 101 12 [1,3,0,9,10,5,0,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step200606 : Forces 13 101 12 [1,3,11,9,10,5,0,0,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step290734 : Forces 13 101 13 [1,3,0,9,10,5,11,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step290735 : Forces 13 101 13 [1,3,12,9,10,5,11,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step290736 : Forces 13 101 13 [1,3,0,9,10,5,11,12,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step290737 : Forces 13 101 13 [1,3,0,9,10,5,11,0,7,12,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step200607 : Forces 13 101 12 [1,3,0,9,10,5,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step290734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290736⟩, True.intro⟩, step290737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290738 : Forces 13 101 13 [1,3,0,9,10,5,0,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step290739 : Forces 13 101 13 [1,3,12,9,10,5,0,11,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step369988 : Forces 13 101 14 [1,3,0,9,10,5,12,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step369989 : Forces 13 101 14 [1,3,13,9,10,5,12,11,7,0,6,2] [] Required := by
  refine collision 1 5 5 9 35 ?_
  decide +kernel

theorem step369990 : Forces 13 101 14 [1,3,0,9,10,5,12,11,7,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step290740 : Forces 13 101 13 [1,3,0,9,10,5,12,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step369988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290741 : Forces 13 101 13 [1,3,0,9,10,5,0,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step200608 : Forces 13 101 12 [1,3,0,9,10,5,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step290738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290739⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290740⟩, True.intro⟩, True.intro⟩, step290741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200609 : Forces 13 101 12 [1,3,0,9,10,5,0,0,7,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step126436 : Forces 13 101 11 [1,3,0,9,10,5,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step200605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200606⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200607⟩, step200608⟩, True.intro⟩, step200609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200610 : Forces 13 101 12 [1,3,0,9,0,5,10,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step200611 : Forces 13 101 12 [1,3,11,9,0,5,10,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step290742 : Forces 13 101 13 [1,3,0,9,11,5,10,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step290743 : Forces 13 101 13 [1,3,12,9,11,5,10,0,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step369991 : Forces 13 101 14 [1,3,0,9,11,5,10,12,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step369992 : Forces 13 101 14 [1,3,13,9,11,5,10,12,7,0,6,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step369993 : Forces 13 101 14 [1,3,0,9,11,5,10,12,7,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step290744 : Forces 13 101 13 [1,3,0,9,11,5,10,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step369991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369992⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290745 : Forces 13 101 13 [1,3,0,9,11,5,10,0,7,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step200612 : Forces 13 101 12 [1,3,0,9,11,5,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step290742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290743⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290744⟩, True.intro⟩, step290745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290746 : Forces 13 101 13 [1,3,0,9,0,5,10,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step290747 : Forces 13 101 13 [1,3,12,9,0,5,10,11,7,0,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step290748 : Forces 13 101 13 [1,3,0,9,12,5,10,11,7,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step290749 : Forces 13 101 13 [1,3,0,9,0,5,10,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step200613 : Forces 13 101 12 [1,3,0,9,0,5,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step290746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290747⟩, True.intro⟩, step290748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290750 : Forces 13 101 13 [1,3,0,9,0,5,10,0,7,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step290751 : Forces 13 101 13 [1,3,12,9,0,5,10,0,7,11,6,2] [] Required := by
  refine collision 1 4 8 11 24 ?_
  decide +kernel

theorem step290752 : Forces 13 101 13 [1,3,0,9,12,5,10,0,7,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step290753 : Forces 13 101 13 [1,3,0,9,0,5,10,12,7,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step200614 : Forces 13 101 12 [1,3,0,9,0,5,10,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step290750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290751⟩, True.intro⟩, step290752⟩, True.intro⟩, True.intro⟩, step290753⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126437 : Forces 13 101 11 [1,3,0,9,0,5,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step200610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200611⟩, True.intro⟩, step200612⟩, True.intro⟩, True.intro⟩, step200613⟩, True.intro⟩, step200614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200615 : Forces 13 101 12 [1,3,0,9,0,5,0,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step290754 : Forces 13 101 13 [1,3,11,9,0,5,0,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step290755 : Forces 13 101 13 [1,3,11,9,12,5,0,10,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step290756 : Forces 13 101 13 [1,3,11,9,0,5,12,10,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step290757 : Forces 13 101 13 [1,3,11,9,0,5,0,10,7,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step200616 : Forces 13 101 12 [1,3,11,9,0,5,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step290754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290755⟩, True.intro⟩, step290756⟩, True.intro⟩, True.intro⟩, step290757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290758 : Forces 13 101 13 [1,3,0,9,11,5,0,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step290759 : Forces 13 101 13 [1,3,12,9,11,5,0,10,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step290760 : Forces 13 101 13 [1,3,0,9,11,5,12,10,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step290761 : Forces 13 101 13 [1,3,0,9,11,5,0,10,7,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step200617 : Forces 13 101 12 [1,3,0,9,11,5,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step290758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290759⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290760⟩, True.intro⟩, True.intro⟩, step290761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290762 : Forces 13 101 13 [1,3,0,9,0,5,11,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step290763 : Forces 13 101 13 [1,3,12,9,0,5,11,10,7,0,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step290764 : Forces 13 101 13 [1,3,0,9,12,5,11,10,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step369994 : Forces 13 101 14 [1,3,0,9,0,5,11,10,7,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step369995 : Forces 13 101 14 [1,3,13,9,0,5,11,10,7,12,6,2] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step369996 : Forces 13 101 14 [1,3,0,9,13,5,11,10,7,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step290765 : Forces 13 101 13 [1,3,0,9,0,5,11,10,7,12,6,2] [] Required := by
  refine splitGap ?_ step369994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369995⟩, True.intro⟩, step369996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200618 : Forces 13 101 12 [1,3,0,9,0,5,11,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step290762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290763⟩, True.intro⟩, step290764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200619 : Forces 13 101 12 [1,3,0,9,0,5,0,10,7,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step126438 : Forces 13 101 11 [1,3,0,9,0,5,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step200615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200616⟩, True.intro⟩, step200617⟩, True.intro⟩, step200618⟩, True.intro⟩, True.intro⟩, step200619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200620 : Forces 13 101 12 [1,3,0,9,0,5,0,0,7,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step200621 : Forces 13 101 12 [1,3,11,9,0,5,0,0,7,10,6,2] [] Required := by
  refine collision 1 4 8 11 23 ?_
  decide +kernel

theorem step200622 : Forces 13 101 12 [1,3,0,9,11,5,0,0,7,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step200623 : Forces 13 101 12 [1,3,0,9,0,5,11,0,7,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step200624 : Forces 13 101 12 [1,3,0,9,0,5,0,11,7,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step126439 : Forces 13 101 11 [1,3,0,9,0,5,0,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step200620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200621⟩, True.intro⟩, step200622⟩, True.intro⟩, step200623⟩, step200624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69396 : Forces 13 101 10 [1,3,0,9,0,5,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step126434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126435⟩, True.intro⟩, step126436⟩, True.intro⟩, step126437⟩, step126438⟩, True.intro⟩, step126439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126440 : Forces 13 101 11 [1,3,0,0,9,5,0,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step126441 : Forces 13 101 11 [1,3,10,0,9,5,0,0,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step200625 : Forces 13 101 12 [1,3,0,10,9,5,0,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step200626 : Forces 13 101 12 [1,3,11,10,9,5,0,0,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step290766 : Forces 13 101 13 [1,3,0,10,9,5,11,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step290767 : Forces 13 101 13 [1,3,12,10,9,5,11,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step290768 : Forces 13 101 13 [1,3,0,10,9,5,11,12,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step290769 : Forces 13 101 13 [1,3,0,10,9,5,11,0,7,12,6,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step200627 : Forces 13 101 12 [1,3,0,10,9,5,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step290766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290767⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290768⟩, True.intro⟩, step290769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290770 : Forces 13 101 13 [1,3,0,10,9,5,0,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step290771 : Forces 13 101 13 [1,3,12,10,9,5,0,11,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step369997 : Forces 13 101 14 [1,3,0,10,9,5,12,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step369998 : Forces 13 101 14 [1,3,13,10,9,5,12,11,7,0,6,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step369999 : Forces 13 101 14 [1,3,0,10,9,5,12,11,7,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step290772 : Forces 13 101 13 [1,3,0,10,9,5,12,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step369997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290773 : Forces 13 101 13 [1,3,0,10,9,5,0,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step200628 : Forces 13 101 12 [1,3,0,10,9,5,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step290770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290771⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290772⟩, True.intro⟩, True.intro⟩, step290773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200629 : Forces 13 101 12 [1,3,0,10,9,5,0,0,7,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step126442 : Forces 13 101 11 [1,3,0,10,9,5,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step200625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200626⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200627⟩, step200628⟩, True.intro⟩, step200629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200630 : Forces 13 101 12 [1,3,0,0,9,5,10,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step200631 : Forces 13 101 12 [1,3,11,0,9,5,10,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step290774 : Forces 13 101 13 [1,3,0,11,9,5,10,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step290775 : Forces 13 101 13 [1,3,12,11,9,5,10,0,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step370000 : Forces 13 101 14 [1,3,0,11,9,5,10,12,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step370001 : Forces 13 101 14 [1,3,13,11,9,5,10,12,7,0,6,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step370002 : Forces 13 101 14 [1,3,0,11,9,5,10,12,7,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step290776 : Forces 13 101 13 [1,3,0,11,9,5,10,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step370000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370001⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290777 : Forces 13 101 13 [1,3,0,11,9,5,10,0,7,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step200632 : Forces 13 101 12 [1,3,0,11,9,5,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step290774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290776⟩, True.intro⟩, step290777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290778 : Forces 13 101 13 [1,3,0,0,9,5,10,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step290779 : Forces 13 101 13 [1,3,12,0,9,5,10,11,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step290780 : Forces 13 101 13 [1,3,0,12,9,5,10,11,7,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step290781 : Forces 13 101 13 [1,3,0,0,9,5,10,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step200633 : Forces 13 101 12 [1,3,0,0,9,5,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step290778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290779⟩, step290780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200634 : Forces 13 101 12 [1,3,0,0,9,5,10,0,7,11,6,2] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step126443 : Forces 13 101 11 [1,3,0,0,9,5,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step200630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200631⟩, step200632⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200633⟩, True.intro⟩, step200634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200635 : Forces 13 101 12 [1,3,0,0,9,5,0,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step200636 : Forces 13 101 12 [1,3,11,0,9,5,0,10,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step290782 : Forces 13 101 13 [1,3,0,11,9,5,0,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step290783 : Forces 13 101 13 [1,3,12,11,9,5,0,10,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step290784 : Forces 13 101 13 [1,3,0,11,9,5,12,10,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step290785 : Forces 13 101 13 [1,3,0,11,9,5,0,10,7,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step200637 : Forces 13 101 12 [1,3,0,11,9,5,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step290782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290783⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290784⟩, True.intro⟩, True.intro⟩, step290785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290786 : Forces 13 101 13 [1,3,0,0,9,5,11,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step290787 : Forces 13 101 13 [1,3,12,0,9,5,11,10,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step290788 : Forces 13 101 13 [1,3,0,12,9,5,11,10,7,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step290789 : Forces 13 101 13 [1,3,0,0,9,5,11,10,7,12,6,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step200638 : Forces 13 101 12 [1,3,0,0,9,5,11,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step290786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290787⟩, step290788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200639 : Forces 13 101 12 [1,3,0,0,9,5,0,10,7,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step126444 : Forces 13 101 11 [1,3,0,0,9,5,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step200635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200636⟩, step200637⟩, True.intro⟩, True.intro⟩, step200638⟩, True.intro⟩, True.intro⟩, step200639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200640 : Forces 13 101 12 [1,3,0,0,9,5,0,0,7,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step200641 : Forces 13 101 12 [1,3,11,0,9,5,0,0,7,10,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step200642 : Forces 13 101 12 [1,3,0,11,9,5,0,0,7,10,6,2] [] Required := by
  refine collision 3 6 8 12 25 ?_
  decide +kernel

theorem step200643 : Forces 13 101 12 [1,3,0,0,9,5,11,0,7,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step200644 : Forces 13 101 12 [1,3,0,0,9,5,0,11,7,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step126445 : Forces 13 101 11 [1,3,0,0,9,5,0,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step200640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200641⟩, step200642⟩, True.intro⟩, True.intro⟩, step200643⟩, step200644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69397 : Forces 13 101 10 [1,3,0,0,9,5,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step126440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126441⟩, step126442⟩, True.intro⟩, True.intro⟩, step126443⟩, step126444⟩, True.intro⟩, step126445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126446 : Forces 13 101 11 [1,3,0,0,0,5,9,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step126447 : Forces 13 101 11 [1,3,10,0,0,5,9,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step200645 : Forces 13 101 12 [1,3,0,10,0,5,9,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step200646 : Forces 13 101 12 [1,3,11,10,0,5,9,0,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step290790 : Forces 13 101 13 [1,3,0,10,11,5,9,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step290791 : Forces 13 101 13 [1,3,12,10,11,5,9,0,7,0,6,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step290792 : Forces 13 101 13 [1,3,0,10,11,5,9,12,7,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step290793 : Forces 13 101 13 [1,3,0,10,11,5,9,0,7,12,6,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step200647 : Forces 13 101 12 [1,3,0,10,11,5,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step290790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290792⟩, True.intro⟩, step290793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290794 : Forces 13 101 13 [1,3,0,10,0,5,9,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step290795 : Forces 13 101 13 [1,3,12,10,0,5,9,11,7,0,6,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step290796 : Forces 13 101 13 [1,3,0,10,12,5,9,11,7,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step290797 : Forces 13 101 13 [1,3,0,10,0,5,9,11,7,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step200648 : Forces 13 101 12 [1,3,0,10,0,5,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step290794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290795⟩, True.intro⟩, step290796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290798 : Forces 13 101 13 [1,3,0,10,0,5,9,0,7,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step290799 : Forces 13 101 13 [1,3,12,10,0,5,9,0,7,11,6,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step290800 : Forces 13 101 13 [1,3,0,10,12,5,9,0,7,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step290801 : Forces 13 101 13 [1,3,0,10,0,5,9,12,7,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step200649 : Forces 13 101 12 [1,3,0,10,0,5,9,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step290798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290799⟩, True.intro⟩, step290800⟩, True.intro⟩, True.intro⟩, step290801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126448 : Forces 13 101 11 [1,3,0,10,0,5,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step200645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200646⟩, True.intro⟩, step200647⟩, True.intro⟩, True.intro⟩, step200648⟩, True.intro⟩, step200649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200650 : Forces 13 101 12 [1,3,0,0,10,5,9,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step200651 : Forces 13 101 12 [1,3,11,0,10,5,9,0,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step290802 : Forces 13 101 13 [1,3,0,11,10,5,9,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step290803 : Forces 13 101 13 [1,3,12,11,10,5,9,0,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step290804 : Forces 13 101 13 [1,3,0,11,10,5,9,12,7,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step370003 : Forces 13 101 14 [1,3,0,11,10,5,9,0,7,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step370004 : Forces 13 101 14 [1,3,13,11,10,5,9,0,7,12,6,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step370005 : Forces 13 101 14 [1,3,0,11,10,5,9,13,7,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step290805 : Forces 13 101 13 [1,3,0,11,10,5,9,0,7,12,6,2] [] Required := by
  refine splitGap ?_ step370003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200652 : Forces 13 101 12 [1,3,0,11,10,5,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step290802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290803⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290804⟩, True.intro⟩, step290805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290806 : Forces 13 101 13 [1,3,0,0,10,5,9,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step290807 : Forces 13 101 13 [1,3,12,0,10,5,9,11,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step290808 : Forces 13 101 13 [1,3,0,12,10,5,9,11,7,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step290809 : Forces 13 101 13 [1,3,0,0,10,5,9,11,7,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step200653 : Forces 13 101 12 [1,3,0,0,10,5,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step290806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290807⟩, step290808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200654 : Forces 13 101 12 [1,3,0,0,10,5,9,0,7,11,6,2] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step126449 : Forces 13 101 11 [1,3,0,0,10,5,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step200650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200651⟩, step200652⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200653⟩, True.intro⟩, step200654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200655 : Forces 13 101 12 [1,3,0,0,0,5,9,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step200656 : Forces 13 101 12 [1,3,11,0,0,5,9,10,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step290810 : Forces 13 101 13 [1,3,0,11,0,5,9,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step290811 : Forces 13 101 13 [1,3,12,11,0,5,9,10,7,0,6,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step290812 : Forces 13 101 13 [1,3,0,11,12,5,9,10,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step290813 : Forces 13 101 13 [1,3,0,11,0,5,9,10,7,12,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step200657 : Forces 13 101 12 [1,3,0,11,0,5,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step290810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290811⟩, True.intro⟩, step290812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290814 : Forces 13 101 13 [1,3,0,0,11,5,9,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step290815 : Forces 13 101 13 [1,3,12,0,11,5,9,10,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step370006 : Forces 13 101 14 [1,3,0,12,11,5,9,10,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step370007 : Forces 13 101 14 [1,3,13,12,11,5,9,10,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step370008 : Forces 13 101 14 [1,3,0,12,11,5,9,10,7,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step290816 : Forces 13 101 13 [1,3,0,12,11,5,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step370006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370007⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290817 : Forces 13 101 13 [1,3,0,0,11,5,9,10,7,12,6,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step200658 : Forces 13 101 12 [1,3,0,0,11,5,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step290814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290815⟩, step290816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200659 : Forces 13 101 12 [1,3,0,0,0,5,9,10,7,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step126450 : Forces 13 101 11 [1,3,0,0,0,5,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step200655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200656⟩, step200657⟩, step200658⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200660 : Forces 13 101 12 [1,3,0,0,0,5,9,0,7,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step200661 : Forces 13 101 12 [1,3,11,0,0,5,9,0,7,10,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step290818 : Forces 13 101 13 [1,3,0,11,0,5,9,0,7,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step290819 : Forces 13 101 13 [1,3,12,11,0,5,9,0,7,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step290820 : Forces 13 101 13 [1,3,0,11,12,5,9,0,7,10,6,2] [] Required := by
  refine collision 3 5 8 11 23 ?_
  decide +kernel

theorem step290821 : Forces 13 101 13 [1,3,0,11,0,5,9,12,7,10,6,2] [] Required := by
  refine priced 10 [(1,p 0x1e314824418820c2),(1,p 0x1e314824318818c2)] ?_
  decide +kernel

theorem step200662 : Forces 13 101 12 [1,3,0,11,0,5,9,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step290818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290819⟩, True.intro⟩, step290820⟩, True.intro⟩, True.intro⟩, step290821⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200663 : Forces 13 101 12 [1,3,0,0,11,5,9,0,7,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step200664 : Forces 13 101 12 [1,3,0,0,0,5,9,11,7,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step126451 : Forces 13 101 11 [1,3,0,0,0,5,9,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step200660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200661⟩, step200662⟩, step200663⟩, True.intro⟩, True.intro⟩, step200664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69398 : Forces 13 101 10 [1,3,0,0,0,5,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step126446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126447⟩, step126448⟩, step126449⟩, True.intro⟩, True.intro⟩, step126450⟩, True.intro⟩, step126451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126452 : Forces 13 101 11 [1,3,0,0,0,5,0,9,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step200665 : Forces 13 101 12 [1,3,10,0,0,5,0,9,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step290822 : Forces 13 101 13 [1,3,10,11,0,5,0,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step436567 : Forces 13 101 16 [1,3,10,11,12,5,0,9,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step436568 : Forces 13 101 16 [1,3,10,11,12,5,15,9,7,0,6,2] [] Required := by
  refine collision 1 4 6 8 24 ?_
  decide +kernel

theorem step436569 : Forces 13 101 16 [1,3,10,11,12,5,0,9,7,15,6,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step414572 : Forces 13 101 15 [1,3,10,11,12,5,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step436567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436568⟩, True.intro⟩, True.intro⟩, step436569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370009 : Forces 13 101 14 [1,3,10,11,12,5,0,9,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step414572
  decide +kernel

theorem step290823 : Forces 13 101 13 [1,3,10,11,12,5,0,9,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step370009
  decide +kernel

theorem step290824 : Forces 13 101 13 [1,3,10,11,0,5,12,9,7,0,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step290825 : Forces 13 101 13 [1,3,10,11,0,5,0,9,7,12,6,2] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step200666 : Forces 13 101 12 [1,3,10,11,0,5,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step290822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290823⟩, True.intro⟩, step290824⟩, True.intro⟩, True.intro⟩, step290825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200667 : Forces 13 101 12 [1,3,10,0,11,5,0,9,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step200668 : Forces 13 101 12 [1,3,10,0,0,5,11,9,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step200669 : Forces 13 101 12 [1,3,10,0,0,5,0,9,7,11,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x1120e61a58841842082102),(714,p 0x111ce61a2108),(2143,p 0x1ce71a2108)] ?_
  decide +kernel

theorem step126453 : Forces 13 101 11 [1,3,10,0,0,5,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step200665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step200666⟩, step200667⟩, True.intro⟩, step200668⟩, True.intro⟩, True.intro⟩, step200669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200670 : Forces 13 101 12 [1,3,0,10,0,5,0,9,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step290826 : Forces 13 101 13 [1,3,11,10,0,5,0,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step370010 : Forces 13 101 14 [1,3,11,10,12,5,0,9,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step370011 : Forces 13 101 14 [1,3,11,10,12,5,13,9,7,0,6,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step370012 : Forces 13 101 14 [1,3,11,10,12,5,0,9,7,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step290827 : Forces 13 101 13 [1,3,11,10,12,5,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step370010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370011⟩, True.intro⟩, True.intro⟩, step370012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290828 : Forces 13 101 13 [1,3,11,10,0,5,12,9,7,0,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step290829 : Forces 13 101 13 [1,3,11,10,0,5,0,9,7,12,6,2] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step200671 : Forces 13 101 12 [1,3,11,10,0,5,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step290826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290827⟩, True.intro⟩, step290828⟩, True.intro⟩, True.intro⟩, step290829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200672 : Forces 13 101 12 [1,3,0,10,11,5,0,9,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step200673 : Forces 13 101 12 [1,3,0,10,0,5,11,9,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step290830 : Forces 13 101 13 [1,3,0,10,0,5,0,9,7,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step290831 : Forces 13 101 13 [1,3,12,10,0,5,0,9,7,11,6,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step290832 : Forces 13 101 13 [1,3,0,10,12,5,0,9,7,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step290833 : Forces 13 101 13 [1,3,0,10,0,5,12,9,7,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step200674 : Forces 13 101 12 [1,3,0,10,0,5,0,9,7,11,6,2] [] Required := by
  refine splitGap ?_ step290830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290831⟩, True.intro⟩, step290832⟩, True.intro⟩, step290833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126454 : Forces 13 101 11 [1,3,0,10,0,5,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step200670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200671⟩, True.intro⟩, step200672⟩, True.intro⟩, step200673⟩, True.intro⟩, True.intro⟩, step200674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200675 : Forces 13 101 12 [1,3,0,0,10,5,0,9,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step200676 : Forces 13 101 12 [1,3,11,0,10,5,0,9,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step290834 : Forces 13 101 13 [1,3,0,11,10,5,0,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step290835 : Forces 13 101 13 [1,3,12,11,10,5,0,9,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step290836 : Forces 13 101 13 [1,3,0,11,10,5,12,9,7,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step370013 : Forces 13 101 14 [1,3,0,11,10,5,0,9,7,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step370014 : Forces 13 101 14 [1,3,13,11,10,5,0,9,7,12,6,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step370015 : Forces 13 101 14 [1,3,0,11,10,5,13,9,7,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step290837 : Forces 13 101 13 [1,3,0,11,10,5,0,9,7,12,6,2] [] Required := by
  refine splitGap ?_ step370013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370014⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200677 : Forces 13 101 12 [1,3,0,11,10,5,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step290834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290835⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290836⟩, True.intro⟩, True.intro⟩, step290837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200678 : Forces 13 101 12 [1,3,0,0,10,5,11,9,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step290838 : Forces 13 101 13 [1,3,0,0,10,5,0,9,7,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step290839 : Forces 13 101 13 [1,3,12,0,10,5,0,9,7,11,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step290840 : Forces 13 101 13 [1,3,0,12,10,5,0,9,7,11,6,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step290841 : Forces 13 101 13 [1,3,0,0,10,5,12,9,7,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step200679 : Forces 13 101 12 [1,3,0,0,10,5,0,9,7,11,6,2] [] Required := by
  refine splitGap ?_ step290838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290839⟩, step290840⟩, True.intro⟩, True.intro⟩, step290841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126455 : Forces 13 101 11 [1,3,0,0,10,5,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step200675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200676⟩, step200677⟩, True.intro⟩, True.intro⟩, step200678⟩, True.intro⟩, True.intro⟩, step200679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200680 : Forces 13 101 12 [1,3,0,0,0,5,10,9,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step200681 : Forces 13 101 12 [1,3,11,0,0,5,10,9,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step290842 : Forces 13 101 13 [1,3,0,11,0,5,10,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step290843 : Forces 13 101 13 [1,3,12,11,0,5,10,9,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step370016 : Forces 13 101 14 [1,3,0,11,12,5,10,9,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step370017 : Forces 13 101 14 [1,3,13,11,12,5,10,9,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step370018 : Forces 13 101 14 [1,3,0,11,12,5,10,9,7,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step290844 : Forces 13 101 13 [1,3,0,11,12,5,10,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step370016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290845 : Forces 13 101 13 [1,3,0,11,0,5,10,9,7,12,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step200682 : Forces 13 101 12 [1,3,0,11,0,5,10,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step290842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290843⟩, True.intro⟩, step290844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200683 : Forces 13 101 12 [1,3,0,0,11,5,10,9,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step200684 : Forces 13 101 12 [1,3,0,0,0,5,10,9,7,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step126456 : Forces 13 101 11 [1,3,0,0,0,5,10,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step200680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200681⟩, step200682⟩, step200683⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126457 : Forces 13 101 11 [1,3,0,0,0,5,0,9,7,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step69399 : Forces 13 101 10 [1,3,0,0,0,5,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step126452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126453⟩, step126454⟩, step126455⟩, True.intro⟩, step126456⟩, True.intro⟩, True.intro⟩, step126457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126458 : Forces 13 101 11 [1,3,0,0,0,5,0,0,7,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0xca649cc44f2c518828c2),(1,p 0x9a641cc3cd24418820c2),(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step126459 : Forces 13 101 11 [1,3,10,0,0,5,0,0,7,9,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x5511ce61a58841842082102),(2857,p 0x44f1ce61a2108)] ?_
  decide +kernel

theorem step200685 : Forces 13 101 12 [1,3,0,10,0,5,0,0,7,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step200686 : Forces 13 101 12 [1,3,11,10,0,5,0,0,7,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step200687 : Forces 13 101 12 [1,3,0,10,11,5,0,0,7,9,6,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step200688 : Forces 13 101 12 [1,3,0,10,0,5,11,0,7,9,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step290846 : Forces 13 101 13 [1,3,0,10,0,5,0,11,7,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step290847 : Forces 13 101 13 [1,3,12,10,0,5,0,11,7,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step290848 : Forces 13 101 13 [1,3,0,10,12,5,0,11,7,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step290849 : Forces 13 101 13 [1,3,0,10,0,5,12,11,7,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step200689 : Forces 13 101 12 [1,3,0,10,0,5,0,11,7,9,6,2] [] Required := by
  refine splitGap ?_ step290846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290847⟩, True.intro⟩, step290848⟩, True.intro⟩, step290849⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126460 : Forces 13 101 11 [1,3,0,10,0,5,0,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step200685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200686⟩, True.intro⟩, step200687⟩, True.intro⟩, step200688⟩, step200689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126461 : Forces 13 101 11 [1,3,0,0,10,5,0,0,7,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step126462 : Forces 13 101 11 [1,3,0,0,0,5,10,0,7,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step126463 : Forces 13 101 11 [1,3,0,0,0,5,0,10,7,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step69400 : Forces 13 101 10 [1,3,0,0,0,5,0,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step126458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126459⟩, step126460⟩, step126461⟩, True.intro⟩, step126462⟩, step126463⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32474 : Forces 13 101 9 [1,3,0,0,0,5,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step69394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69395⟩, step69396⟩, step69397⟩, True.intro⟩, step69398⟩, step69399⟩, True.intro⟩, step69400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14505 : Forces 13 101 8 [1,3,0,0,0,5,0,0,7,0,6,2] [] Required := by
  refine advance 10 12 ?_ step32474
  decide +kernel

end Pure13L101
