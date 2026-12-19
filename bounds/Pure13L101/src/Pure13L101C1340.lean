import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38666 : Forces 13 101 9 [1,0,7,0,0,0,3,0,5,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step141703 : Forces 13 101 11 [1,8,7,0,0,0,3,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step219563 : Forces 13 101 12 [1,8,7,10,0,0,3,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step312678 : Forces 13 101 13 [1,8,7,10,11,0,3,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step312679 : Forces 13 101 13 [1,8,7,10,11,12,3,0,5,0,4,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step312680 : Forces 13 101 13 [1,8,7,10,11,0,3,12,5,0,4,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step312681 : Forces 13 101 13 [1,8,7,10,11,0,3,0,5,12,4,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step219564 : Forces 13 101 12 [1,8,7,10,11,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step312678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312679⟩, True.intro⟩, step312680⟩, True.intro⟩, step312681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312682 : Forces 13 101 13 [1,8,7,10,0,11,3,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step312683 : Forces 13 101 13 [1,8,7,10,12,11,3,0,5,0,4,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step312684 : Forces 13 101 13 [1,8,7,10,0,11,3,12,5,0,4,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step312685 : Forces 13 101 13 [1,8,7,10,0,11,3,0,5,12,4,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step219565 : Forces 13 101 12 [1,8,7,10,0,11,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step312682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312683⟩, True.intro⟩, True.intro⟩, step312684⟩, True.intro⟩, step312685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219566 : Forces 13 101 12 [1,8,7,10,0,0,3,11,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step219567 : Forces 13 101 12 [1,8,7,10,0,0,3,0,5,11,4,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step141704 : Forces 13 101 11 [1,8,7,10,0,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step219563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219564⟩, step219565⟩, True.intro⟩, step219566⟩, True.intro⟩, step219567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219568 : Forces 13 101 12 [1,8,7,0,10,0,3,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step312686 : Forces 13 101 13 [1,8,7,11,10,0,3,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step312687 : Forces 13 101 13 [1,8,7,11,10,12,3,0,5,0,4,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step312688 : Forces 13 101 13 [1,8,7,11,10,0,3,12,5,0,4,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step312689 : Forces 13 101 13 [1,8,7,11,10,0,3,0,5,12,4,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step219569 : Forces 13 101 12 [1,8,7,11,10,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step312686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312687⟩, True.intro⟩, step312688⟩, True.intro⟩, step312689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312690 : Forces 13 101 13 [1,8,7,0,10,11,3,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step383522 : Forces 13 101 14 [1,8,7,12,10,11,3,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step383523 : Forces 13 101 14 [1,8,7,12,10,11,3,13,5,0,4,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step383524 : Forces 13 101 14 [1,8,7,12,10,11,3,0,5,13,4,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step312691 : Forces 13 101 13 [1,8,7,12,10,11,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step383522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383523⟩, True.intro⟩, step383524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312692 : Forces 13 101 13 [1,8,7,0,10,11,3,12,5,0,4,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step312693 : Forces 13 101 13 [1,8,7,0,10,11,3,0,5,12,4,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step219570 : Forces 13 101 12 [1,8,7,0,10,11,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step312690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step312691⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312692⟩, True.intro⟩, step312693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219571 : Forces 13 101 12 [1,8,7,0,10,0,3,11,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step219572 : Forces 13 101 12 [1,8,7,0,10,0,3,0,5,11,4,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step141705 : Forces 13 101 11 [1,8,7,0,10,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step219568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step219569⟩, True.intro⟩, step219570⟩, True.intro⟩, step219571⟩, True.intro⟩, step219572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219573 : Forces 13 101 12 [1,8,7,0,0,10,3,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step312694 : Forces 13 101 13 [1,8,7,11,0,10,3,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step421775 : Forces 13 101 15 [1,8,7,11,12,10,3,0,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step421776 : Forces 13 101 15 [1,8,7,11,12,10,3,14,5,0,4,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step421777 : Forces 13 101 15 [1,8,7,11,12,10,3,0,5,14,4,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step383525 : Forces 13 101 14 [1,8,7,11,12,10,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step421775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421776⟩, True.intro⟩, step421777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312695 : Forces 13 101 13 [1,8,7,11,12,10,3,0,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step383525
  decide +kernel

theorem step312696 : Forces 13 101 13 [1,8,7,11,0,10,3,12,5,0,4,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step312697 : Forces 13 101 13 [1,8,7,11,0,10,3,0,5,12,4,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step219574 : Forces 13 101 12 [1,8,7,11,0,10,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step312694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312695⟩, True.intro⟩, True.intro⟩, step312696⟩, True.intro⟩, step312697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312698 : Forces 13 101 13 [1,8,7,0,11,10,3,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step421778 : Forces 13 101 15 [1,8,7,12,11,10,3,0,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step421779 : Forces 13 101 15 [1,8,7,12,11,10,3,14,5,0,4,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step421780 : Forces 13 101 15 [1,8,7,12,11,10,3,0,5,14,4,2] [] Required := by
  refine collision 3 5 8 11 23 ?_
  decide +kernel

theorem step383526 : Forces 13 101 14 [1,8,7,12,11,10,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step421778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421779⟩, True.intro⟩, step421780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312699 : Forces 13 101 13 [1,8,7,12,11,10,3,0,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step383526
  decide +kernel

theorem step312700 : Forces 13 101 13 [1,8,7,0,11,10,3,12,5,0,4,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step312701 : Forces 13 101 13 [1,8,7,0,11,10,3,0,5,12,4,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step219575 : Forces 13 101 12 [1,8,7,0,11,10,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step312698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step312699⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312700⟩, True.intro⟩, step312701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219576 : Forces 13 101 12 [1,8,7,0,0,10,3,11,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step219577 : Forces 13 101 12 [1,8,7,0,0,10,3,0,5,11,4,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step141706 : Forces 13 101 11 [1,8,7,0,0,10,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step219573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step219574⟩, step219575⟩, True.intro⟩, True.intro⟩, step219576⟩, True.intro⟩, step219577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141707 : Forces 13 101 11 [1,8,7,0,0,0,3,10,5,0,4,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step141708 : Forces 13 101 11 [1,8,7,0,0,0,3,0,5,10,4,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step81053 : Forces 13 101 10 [1,8,7,0,0,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step141703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141704⟩, step141705⟩, step141706⟩, True.intro⟩, step141707⟩, True.intro⟩, step141708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38667 : Forces 13 101 9 [1,8,7,0,0,0,3,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step81053
  decide +kernel

theorem step81054 : Forces 13 101 10 [1,0,7,8,0,0,3,0,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a2394814a3162882),(1,p 0x193149264a0e44f18a4122082),(1,p 0x314a26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step219578 : Forces 13 101 12 [1,9,7,8,0,0,3,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step312702 : Forces 13 101 13 [1,9,7,8,11,0,3,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step312703 : Forces 13 101 13 [1,9,7,8,11,12,3,0,5,0,4,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step312704 : Forces 13 101 13 [1,9,7,8,11,0,3,12,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step312705 : Forces 13 101 13 [1,9,7,8,11,0,3,0,5,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step219579 : Forces 13 101 12 [1,9,7,8,11,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step312702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312703⟩, True.intro⟩, step312704⟩, True.intro⟩, step312705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219580 : Forces 13 101 12 [1,9,7,8,0,11,3,0,5,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step219581 : Forces 13 101 12 [1,9,7,8,0,0,3,11,5,0,4,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step219582 : Forces 13 101 12 [1,9,7,8,0,0,3,0,5,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step141709 : Forces 13 101 11 [1,9,7,8,0,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step219578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219579⟩, step219580⟩, True.intro⟩, step219581⟩, True.intro⟩, step219582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81055 : Forces 13 101 10 [1,9,7,8,0,0,3,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step141709
  decide +kernel

theorem step81056 : Forces 13 101 10 [1,0,7,8,9,0,3,0,5,0,4,2] [] Required := by
  refine priced 10003 [(417,p 0x19314932620e4c931439881cc3162882),(833,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step81057 : Forces 13 101 10 [1,0,7,8,0,9,3,0,5,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e394818a3122082),(1,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step81058 : Forces 13 101 10 [1,0,7,8,0,0,3,9,5,0,4,2] [] Required := by
  refine priced 10004 [(278,p 0x19314918a40c51c9a641481ca3162882),(278,p 0x19314918a40c51c9a239481ca3162882),(555,p 0x64b52489a294814a3122082),(556,p 0x14a50f14a50e1882)] ?_
  decide +kernel

theorem step81059 : Forces 13 101 10 [1,0,7,8,0,0,3,0,5,9,4,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step38668 : Forces 13 101 9 [1,0,7,8,0,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step81054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step81055⟩, True.intro⟩, True.intro⟩, step81056⟩, step81057⟩, True.intro⟩, step81058⟩, True.intro⟩, step81059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81060 : Forces 13 101 10 [1,0,7,0,8,0,3,0,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step219583 : Forces 13 101 12 [1,9,7,0,8,0,3,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step312706 : Forces 13 101 13 [1,9,7,11,8,0,3,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step312707 : Forces 13 101 13 [1,9,7,11,8,12,3,0,5,0,4,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step312708 : Forces 13 101 13 [1,9,7,11,8,0,3,12,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step312709 : Forces 13 101 13 [1,9,7,11,8,0,3,0,5,12,4,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step219584 : Forces 13 101 12 [1,9,7,11,8,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step312706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312707⟩, True.intro⟩, step312708⟩, True.intro⟩, step312709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312710 : Forces 13 101 13 [1,9,7,0,8,11,3,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step312711 : Forces 13 101 13 [1,9,7,12,8,11,3,0,5,0,4,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step312712 : Forces 13 101 13 [1,9,7,0,8,11,3,12,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step312713 : Forces 13 101 13 [1,9,7,0,8,11,3,0,5,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step219585 : Forces 13 101 12 [1,9,7,0,8,11,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step312710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step312711⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312712⟩, True.intro⟩, step312713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219586 : Forces 13 101 12 [1,9,7,0,8,0,3,11,5,0,4,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step219587 : Forces 13 101 12 [1,9,7,0,8,0,3,0,5,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step141710 : Forces 13 101 11 [1,9,7,0,8,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step219583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step219584⟩, True.intro⟩, step219585⟩, True.intro⟩, step219586⟩, True.intro⟩, step219587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81061 : Forces 13 101 10 [1,9,7,0,8,0,3,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step141710
  decide +kernel

theorem step141711 : Forces 13 101 11 [1,0,7,9,8,0,3,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step141712 : Forces 13 101 11 [1,10,7,9,8,0,3,0,5,0,4,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step141713 : Forces 13 101 11 [1,0,7,9,8,10,3,0,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step141714 : Forces 13 101 11 [1,0,7,9,8,0,3,10,5,0,4,2] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520628e4c931441881cc3162882),(208,p 0x64c5246290314726418a1cc4162882)] ?_
  decide +kernel

theorem step141715 : Forces 13 101 11 [1,0,7,9,8,0,3,0,5,10,4,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step81062 : Forces 13 101 10 [1,0,7,9,8,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step141711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step141712⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141713⟩, True.intro⟩, step141714⟩, True.intro⟩, step141715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141716 : Forces 13 101 11 [1,0,7,0,8,9,3,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step141717 : Forces 13 101 11 [1,10,7,0,8,9,3,0,5,0,4,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step141718 : Forces 13 101 11 [1,0,7,10,8,9,3,0,5,0,4,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step141719 : Forces 13 101 11 [1,0,7,0,8,9,3,10,5,0,4,2] [] Required := by
  refine priced 10002 [(833,p 0xc98a48f1483122082),(834,p 0xc98a48d10830e1882)] ?_
  decide +kernel

theorem step141720 : Forces 13 101 11 [1,0,7,0,8,9,3,0,5,10,4,2] [] Required := by
  refine priced 10000 [(357,p 0x32620e29061082911c83162882),(1072,p 0x11210710830b10830e1882),(714,p 0x890838b10830e1882)] ?_
  decide +kernel

theorem step81063 : Forces 13 101 10 [1,0,7,0,8,9,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step141716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step141717⟩, True.intro⟩, step141718⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141719⟩, True.intro⟩, step141720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81064 : Forces 13 101 10 [1,0,7,0,8,0,3,9,5,0,4,2] [] Required := by
  refine priced 9998 [(625,p 0x19314918a40c51c99262911c83162882),(208,p 0x19314918a40c51c992628d1483162882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step81065 : Forces 13 101 10 [1,0,7,0,8,0,3,0,5,9,4,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step38669 : Forces 13 101 9 [1,0,7,0,8,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step81060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step81061⟩, True.intro⟩, step81062⟩, True.intro⟩, step81063⟩, True.intro⟩, step81064⟩, True.intro⟩, step81065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81066 : Forces 13 101 10 [1,0,7,0,0,8,3,0,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step312714 : Forces 13 101 13 [1,9,7,0,0,8,3,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step312715 : Forces 13 101 13 [1,9,7,12,0,8,3,0,5,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step383527 : Forces 13 101 14 [1,9,7,0,12,8,3,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step383528 : Forces 13 101 14 [1,9,7,13,12,8,3,0,5,0,4,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step383529 : Forces 13 101 14 [1,9,7,0,12,8,3,13,5,0,4,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step383530 : Forces 13 101 14 [1,9,7,0,12,8,3,0,5,13,4,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step312716 : Forces 13 101 13 [1,9,7,0,12,8,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step383527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383528⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383529⟩, True.intro⟩, step383530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312717 : Forces 13 101 13 [1,9,7,0,0,8,3,12,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step312718 : Forces 13 101 13 [1,9,7,0,0,8,3,0,5,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step219588 : Forces 13 101 12 [1,9,7,0,0,8,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step312714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step312715⟩, step312716⟩, True.intro⟩, True.intro⟩, step312717⟩, True.intro⟩, step312718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141721 : Forces 13 101 11 [1,9,7,0,0,8,3,0,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step219588
  decide +kernel

theorem step81067 : Forces 13 101 10 [1,9,7,0,0,8,3,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step141721
  decide +kernel

theorem step81068 : Forces 13 101 10 [1,0,7,9,0,8,3,0,5,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e394818a3122082),(1,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step141722 : Forces 13 101 11 [1,0,7,0,9,8,3,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step141723 : Forces 13 101 11 [1,10,7,0,9,8,3,0,5,0,4,2] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step141724 : Forces 13 101 11 [1,0,7,10,9,8,3,0,5,0,4,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step141725 : Forces 13 101 11 [1,0,7,0,9,8,3,10,5,0,4,2] [] Required := by
  refine priced 10002 [(833,p 0xc98a48f1483122082),(834,p 0xc98a48d10830e1882)] ?_
  decide +kernel

theorem step141726 : Forces 13 101 11 [1,0,7,0,9,8,3,0,5,10,4,2] [] Required := by
  refine priced 10004 [(88,p 0x32620e310612828f1c83162882),(965,p 0x13250710830d1083122082),(175,p 0x13250710830d10830e1882),(526,p 0x13210710830d10830e1882),(176,p 0x13210710830910830e1882)] ?_
  decide +kernel

theorem step81069 : Forces 13 101 10 [1,0,7,0,9,8,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step141722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step141723⟩, True.intro⟩, step141724⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141725⟩, True.intro⟩, step141726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81070 : Forces 13 101 10 [1,0,7,0,0,8,3,9,5,0,4,2] [] Required := by
  refine priced 9997 [(769,p 0xc98a48c520628e4cf1883162882),(769,p 0x52942c910830e1882)] ?_
  decide +kernel

theorem step81071 : Forces 13 101 10 [1,0,7,0,0,8,3,0,5,9,4,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step38670 : Forces 13 101 9 [1,0,7,0,0,8,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step81066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step81067⟩, True.intro⟩, step81068⟩, step81069⟩, True.intro⟩, True.intro⟩, step81070⟩, True.intro⟩, step81071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38671 : Forces 13 101 9 [1,0,7,0,0,0,3,8,5,0,4,2] [] Required := by
  refine priced 10003 [(593,p 0x326292314818a3934cf1883162882),(222,p 0x326292314818a39344d1483162882),(222,p 0x14a50f2c910830e1882),(407,p 0xf2c910830e1882),(223,p 0x3cb10840e1882),(37,p 0x14a50a1082)] ?_
  decide +kernel

theorem step38672 : Forces 13 101 9 [1,0,7,0,0,0,3,0,5,8,4,2] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step17388 : Forces 13 101 8 [1,0,7,0,0,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step38666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38667⟩, True.intro⟩, step38668⟩, step38669⟩, step38670⟩, True.intro⟩, step38671⟩, True.intro⟩, step38672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38673 : Forces 13 101 9 [1,0,0,7,0,0,3,0,5,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c9283934472905962882),(1,p 0x64c52499283913c62904922082),(1,p 0xc528990838f34529038e1882)] ?_
  decide +kernel

theorem step141727 : Forces 13 101 11 [1,8,0,7,0,0,3,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step219589 : Forces 13 101 12 [1,8,10,7,0,0,3,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step219590 : Forces 13 101 12 [1,8,10,7,11,0,3,0,5,0,4,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step312719 : Forces 13 101 13 [1,8,10,7,0,11,3,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step312720 : Forces 13 101 13 [1,8,10,7,12,11,3,0,5,0,4,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step312721 : Forces 13 101 13 [1,8,10,7,0,11,3,12,5,0,4,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step312722 : Forces 13 101 13 [1,8,10,7,0,11,3,0,5,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step219591 : Forces 13 101 12 [1,8,10,7,0,11,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step312719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312720⟩, True.intro⟩, True.intro⟩, step312721⟩, True.intro⟩, step312722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219592 : Forces 13 101 12 [1,8,10,7,0,0,3,11,5,0,4,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step219593 : Forces 13 101 12 [1,8,10,7,0,0,3,0,5,11,4,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step141728 : Forces 13 101 11 [1,8,10,7,0,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step219589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219590⟩, step219591⟩, True.intro⟩, step219592⟩, True.intro⟩, step219593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219594 : Forces 13 101 12 [1,8,0,7,10,0,3,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step312723 : Forces 13 101 13 [1,8,11,7,10,0,3,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step312724 : Forces 13 101 13 [1,8,11,7,10,12,3,0,5,0,4,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step312725 : Forces 13 101 13 [1,8,11,7,10,0,3,12,5,0,4,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step312726 : Forces 13 101 13 [1,8,11,7,10,0,3,0,5,12,4,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step219595 : Forces 13 101 12 [1,8,11,7,10,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step312723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312724⟩, True.intro⟩, step312725⟩, True.intro⟩, step312726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312727 : Forces 13 101 13 [1,8,0,7,10,11,3,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step312728 : Forces 13 101 13 [1,8,12,7,10,11,3,0,5,0,4,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step312729 : Forces 13 101 13 [1,8,0,7,10,11,3,12,5,0,4,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step312730 : Forces 13 101 13 [1,8,0,7,10,11,3,0,5,12,4,2] [] Required := by
  refine collision 4 6 8 11 21 ?_
  decide +kernel

theorem step219596 : Forces 13 101 12 [1,8,0,7,10,11,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step312727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312729⟩, True.intro⟩, step312730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312731 : Forces 13 101 13 [1,8,0,7,10,0,3,11,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step312732 : Forces 13 101 13 [1,8,12,7,10,0,3,11,5,0,4,2] [] Required := by
  refine collision 2 4 6 9 19 ?_
  decide +kernel

theorem step312733 : Forces 13 101 13 [1,8,0,7,10,12,3,11,5,0,4,2] [] Required := by
  refine priced 9998 [(769,p 0x19314918a40c51c528c3c518828c2),(1539,p 0x18c6)] ?_
  decide +kernel

theorem step312734 : Forces 13 101 13 [1,8,0,7,10,0,3,11,5,12,4,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step219597 : Forces 13 101 12 [1,8,0,7,10,0,3,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step312731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312732⟩, True.intro⟩, True.intro⟩, step312733⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219598 : Forces 13 101 12 [1,8,0,7,10,0,3,0,5,11,4,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step141729 : Forces 13 101 11 [1,8,0,7,10,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step219594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219595⟩, True.intro⟩, True.intro⟩, step219596⟩, True.intro⟩, step219597⟩, True.intro⟩, step219598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219599 : Forces 13 101 12 [1,8,0,7,0,10,3,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step312735 : Forces 13 101 13 [1,8,11,7,0,10,3,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step312736 : Forces 13 101 13 [1,8,11,7,12,10,3,0,5,0,4,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step312737 : Forces 13 101 13 [1,8,11,7,0,10,3,12,5,0,4,2] [] Required := by
  refine collision 0 3 6 9 20 ?_
  decide +kernel

theorem step312738 : Forces 13 101 13 [1,8,11,7,0,10,3,0,5,12,4,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step219600 : Forces 13 101 12 [1,8,11,7,0,10,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step312735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312736⟩, True.intro⟩, True.intro⟩, step312737⟩, True.intro⟩, step312738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312739 : Forces 13 101 13 [1,8,0,7,11,10,3,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step312740 : Forces 13 101 13 [1,8,12,7,11,10,3,0,5,0,4,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step312741 : Forces 13 101 13 [1,8,0,7,11,10,3,12,5,0,4,2] [] Required := by
  refine priced 9998 [(769,p 0x19314918a40c51c528c3c518828c2),(1539,p 0x18c6)] ?_
  decide +kernel

theorem step312742 : Forces 13 101 13 [1,8,0,7,11,10,3,0,5,12,4,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step219601 : Forces 13 101 12 [1,8,0,7,11,10,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step312739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312741⟩, True.intro⟩, step312742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312743 : Forces 13 101 13 [1,8,0,7,0,10,3,11,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step312744 : Forces 13 101 13 [1,8,12,7,0,10,3,11,5,0,4,2] [] Required := by
  refine collision 2 4 6 9 19 ?_
  decide +kernel

theorem step312745 : Forces 13 101 13 [1,8,0,7,12,10,3,11,5,0,4,2] [] Required := by
  refine collision 3 5 6 9 19 ?_
  decide +kernel

theorem step312746 : Forces 13 101 13 [1,8,0,7,0,10,3,11,5,12,4,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step219602 : Forces 13 101 12 [1,8,0,7,0,10,3,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step312743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312744⟩, True.intro⟩, step312745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312747 : Forces 13 101 13 [1,8,0,7,0,10,3,0,5,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step312748 : Forces 13 101 13 [1,8,12,7,0,10,3,0,5,11,4,2] [] Required := by
  refine collision 1 3 8 11 20 ?_
  decide +kernel

theorem step312749 : Forces 13 101 13 [1,8,0,7,12,10,3,0,5,11,4,2] [] Required := by
  refine collision 4 6 8 12 22 ?_
  decide +kernel

theorem step312750 : Forces 13 101 13 [1,8,0,7,0,10,3,12,5,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step219603 : Forces 13 101 12 [1,8,0,7,0,10,3,0,5,11,4,2] [] Required := by
  refine splitGap ?_ step312747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312748⟩, True.intro⟩, step312749⟩, True.intro⟩, True.intro⟩, step312750⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141730 : Forces 13 101 11 [1,8,0,7,0,10,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step219599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219600⟩, True.intro⟩, step219601⟩, True.intro⟩, True.intro⟩, step219602⟩, True.intro⟩, step219603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219604 : Forces 13 101 12 [1,8,0,7,0,0,3,10,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step219605 : Forces 13 101 12 [1,8,11,7,0,0,3,10,5,0,4,2] [] Required := by
  refine collision 2 4 6 9 18 ?_
  decide +kernel

theorem step219606 : Forces 13 101 12 [1,8,0,7,11,0,3,10,5,0,4,2] [] Required := by
  refine collision 3 5 6 9 18 ?_
  decide +kernel

theorem step312751 : Forces 13 101 13 [1,8,0,7,0,11,3,10,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step447563 : Forces 13 101 17 [1,8,12,7,0,11,3,10,5,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step447564 : Forces 13 101 17 [1,8,12,7,16,11,3,10,5,0,4,2] [] Required := by
  refine collision 1 4 4 6 27 ?_
  decide +kernel

theorem step447565 : Forces 13 101 17 [1,8,12,7,0,11,3,10,5,16,4,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step440056 : Forces 13 101 16 [1,8,12,7,0,11,3,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step447563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421781 : Forces 13 101 15 [1,8,12,7,0,11,3,10,5,0,4,2] [] Required := by
  refine advance 7 9 ?_ step440056
  decide +kernel

theorem step383531 : Forces 13 101 14 [1,8,12,7,0,11,3,10,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step421781
  decide +kernel

theorem step312752 : Forces 13 101 13 [1,8,12,7,0,11,3,10,5,0,4,2] [] Required := by
  refine advance 6 8 ?_ step383531
  decide +kernel

theorem step312753 : Forces 13 101 13 [1,8,0,7,12,11,3,10,5,0,4,2] [] Required := by
  refine priced 9998 [(769,p 0x19314918a40c51c528c3c518828c2),(1539,p 0x18c6)] ?_
  decide +kernel

theorem step312754 : Forces 13 101 13 [1,8,0,7,0,11,3,10,5,12,4,2] [] Required := by
  refine collision 6 9 9 12 18 ?_
  decide +kernel

theorem step219607 : Forces 13 101 12 [1,8,0,7,0,11,3,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step312751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312752⟩, True.intro⟩, step312753⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219608 : Forces 13 101 12 [1,8,0,7,0,0,3,10,5,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step141731 : Forces 13 101 11 [1,8,0,7,0,0,3,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step219604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219605⟩, True.intro⟩, step219606⟩, step219607⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141732 : Forces 13 101 11 [1,8,0,7,0,0,3,0,5,10,4,2] [] Required := by
  refine priced 4 [(1,p 0x4c941c79e294824318818c2)] ?_
  decide +kernel

theorem step81072 : Forces 13 101 10 [1,8,0,7,0,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step141727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141728⟩, True.intro⟩, step141729⟩, step141730⟩, True.intro⟩, step141731⟩, True.intro⟩, step141732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38674 : Forces 13 101 9 [1,8,0,7,0,0,3,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step81072
  decide +kernel

theorem step81073 : Forces 13 101 10 [1,0,8,7,0,0,3,0,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a2394814a3162882),(1,p 0x193149264a0e44f18a4122082),(1,p 0x314a26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step219609 : Forces 13 101 12 [1,9,8,7,0,0,3,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step219610 : Forces 13 101 12 [1,9,8,7,11,0,3,0,5,0,4,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step219611 : Forces 13 101 12 [1,9,8,7,0,11,3,0,5,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step312755 : Forces 13 101 13 [1,9,8,7,0,0,3,11,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step312756 : Forces 13 101 13 [1,9,8,7,12,0,3,11,5,0,4,2] [] Required := by
  refine collision 3 5 6 9 19 ?_
  decide +kernel

theorem step312757 : Forces 13 101 13 [1,9,8,7,0,12,3,11,5,0,4,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step312758 : Forces 13 101 13 [1,9,8,7,0,0,3,11,5,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step219612 : Forces 13 101 12 [1,9,8,7,0,0,3,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step312755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312756⟩, step312757⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219613 : Forces 13 101 12 [1,9,8,7,0,0,3,0,5,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step141733 : Forces 13 101 11 [1,9,8,7,0,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step219609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219610⟩, step219611⟩, True.intro⟩, step219612⟩, True.intro⟩, step219613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81074 : Forces 13 101 10 [1,9,8,7,0,0,3,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step141733
  decide +kernel

theorem step81075 : Forces 13 101 10 [1,0,8,7,9,0,3,0,5,0,4,2] [] Required := by
  refine priced 10003 [(417,p 0x19314932620e4c931439881cc3162882),(833,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step81076 : Forces 13 101 10 [1,0,8,7,0,9,3,0,5,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e394818a3122082),(1,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step81077 : Forces 13 101 10 [1,0,8,7,0,0,3,9,5,0,4,2] [] Required := by
  refine priced 10004 [(278,p 0x19314918a40c51c9a641481ca3162882),(278,p 0x19314918a40c51c9a239481ca3162882),(555,p 0x64b52489a294814a3122082),(556,p 0x14a50f14a50e1882)] ?_
  decide +kernel

theorem step81078 : Forces 13 101 10 [1,0,8,7,0,0,3,0,5,9,4,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step38675 : Forces 13 101 9 [1,0,8,7,0,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step81073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step81074⟩, True.intro⟩, True.intro⟩, step81075⟩, step81076⟩, True.intro⟩, step81077⟩, True.intro⟩, step81078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81079 : Forces 13 101 10 [1,0,0,7,8,0,3,0,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step219614 : Forces 13 101 12 [1,9,0,7,8,0,3,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step312759 : Forces 13 101 13 [1,9,11,7,8,0,3,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step312760 : Forces 13 101 13 [1,9,11,7,8,12,3,0,5,0,4,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step312761 : Forces 13 101 13 [1,9,11,7,8,0,3,12,5,0,4,2] [] Required := by
  refine collision 1 3 6 9 20 ?_
  decide +kernel

theorem step312762 : Forces 13 101 13 [1,9,11,7,8,0,3,0,5,12,4,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step219615 : Forces 13 101 12 [1,9,11,7,8,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step312759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312760⟩, True.intro⟩, step312761⟩, True.intro⟩, step312762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312763 : Forces 13 101 13 [1,9,0,7,8,11,3,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step312764 : Forces 13 101 13 [1,9,12,7,8,11,3,0,5,0,4,2] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step312765 : Forces 13 101 13 [1,9,0,7,8,11,3,12,5,0,4,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step312766 : Forces 13 101 13 [1,9,0,7,8,11,3,0,5,12,4,2] [] Required := by
  refine priced 4 [(1,p 0x264a0e24318818c2)] ?_
  decide +kernel

theorem step219616 : Forces 13 101 12 [1,9,0,7,8,11,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step312763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312765⟩, True.intro⟩, step312766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219617 : Forces 13 101 12 [1,9,0,7,8,0,3,11,5,0,4,2] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520628e4c931441883c518828c2),(416,p 0xc98a48c520628e4c8314418834518828c2),(1250,p 0x18c6)] ?_
  decide +kernel

theorem step219618 : Forces 13 101 12 [1,9,0,7,8,0,3,0,5,11,4,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step141734 : Forces 13 101 11 [1,9,0,7,8,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step219614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219615⟩, True.intro⟩, True.intro⟩, step219616⟩, True.intro⟩, step219617⟩, True.intro⟩, step219618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81080 : Forces 13 101 10 [1,9,0,7,8,0,3,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step141734
  decide +kernel

theorem step81081 : Forces 13 101 10 [1,0,9,7,8,0,3,0,5,0,4,2] [] Required := by
  refine priced 10003 [(417,p 0x19314932620e4c931439881cc3162882),(833,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step81082 : Forces 13 101 10 [1,0,0,7,8,9,3,0,5,0,4,2] [] Required := by
  refine priced 13 [(1,p 0xc98a49525071283084145922082),(1,p 0x64c52499283884184922082)] ?_
  decide +kernel

theorem step81083 : Forces 13 101 10 [1,0,0,7,8,0,3,9,5,0,4,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c99262883105962882),(417,p 0x731838a1082),(833,p 0x38a1082)] ?_
  decide +kernel

theorem step81084 : Forces 13 101 10 [1,0,0,7,8,0,3,0,5,9,4,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step38676 : Forces 13 101 9 [1,0,0,7,8,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step81079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step81080⟩, step81081⟩, True.intro⟩, True.intro⟩, step81082⟩, True.intro⟩, step81083⟩, True.intro⟩, step81084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38677 : Forces 13 101 9 [1,0,0,7,0,8,3,0,5,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c72904922082)] ?_
  decide +kernel

theorem step38678 : Forces 13 101 9 [1,0,0,7,0,0,3,8,5,0,4,2] [] Required := by
  refine priced 9999 [(417,p 0x326292314818a3934c82907962882),(416,p 0x326292314818a3934472905962882),(417,p 0x731838a1082),(1250,p 0x38a1082)] ?_
  decide +kernel

theorem step38679 : Forces 13 101 9 [1,0,0,7,0,0,3,0,5,8,4,2] [] Required := by
  refine priced 10000 [(263,p 0xc9883913c72905922082),(526,p 0x99283913c62905922082),(527,p 0x992838f3c62904922082),(263,p 0x990838f34529048a1082),(789,p 0x890838f2c529038a1082)] ?_
  decide +kernel

theorem step17389 : Forces 13 101 8 [1,0,0,7,0,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step38673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38674⟩, step38675⟩, True.intro⟩, step38676⟩, step38677⟩, True.intro⟩, step38678⟩, True.intro⟩, step38679⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
