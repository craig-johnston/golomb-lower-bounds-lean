import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step150931 : Forces 13 101 11 [1,7,0,0,0,4,9,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step230564 : Forces 13 101 12 [1,7,10,0,0,4,9,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step324705 : Forces 13 101 13 [1,7,10,11,0,4,9,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step426762 : Forces 13 101 15 [1,7,10,11,12,4,9,0,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step426763 : Forces 13 101 15 [1,7,10,11,12,4,9,14,6,0,3,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step426764 : Forces 13 101 15 [1,7,10,11,12,4,9,0,6,14,3,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step391483 : Forces 13 101 14 [1,7,10,11,12,4,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step426762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426763⟩, True.intro⟩, step426764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324706 : Forces 13 101 13 [1,7,10,11,12,4,9,0,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step391483
  decide +kernel

theorem step324707 : Forces 13 101 13 [1,7,10,11,0,4,9,12,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step324708 : Forces 13 101 13 [1,7,10,11,0,4,9,0,6,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step230565 : Forces 13 101 12 [1,7,10,11,0,4,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step324705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324706⟩, True.intro⟩, True.intro⟩, step324707⟩, True.intro⟩, step324708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324709 : Forces 13 101 13 [1,7,10,0,11,4,9,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step426765 : Forces 13 101 15 [1,7,10,12,11,4,9,0,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step426766 : Forces 13 101 15 [1,7,10,12,11,4,9,14,6,0,3,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step426767 : Forces 13 101 15 [1,7,10,12,11,4,9,0,6,14,3,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step391484 : Forces 13 101 14 [1,7,10,12,11,4,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step426765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426766⟩, True.intro⟩, step426767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324710 : Forces 13 101 13 [1,7,10,12,11,4,9,0,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step391484
  decide +kernel

theorem step324711 : Forces 13 101 13 [1,7,10,0,11,4,9,12,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step324712 : Forces 13 101 13 [1,7,10,0,11,4,9,0,6,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step230566 : Forces 13 101 12 [1,7,10,0,11,4,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step324709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324710⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324711⟩, True.intro⟩, step324712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230567 : Forces 13 101 12 [1,7,10,0,0,4,9,11,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step230568 : Forces 13 101 12 [1,7,10,0,0,4,9,0,6,11,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step150932 : Forces 13 101 11 [1,7,10,0,0,4,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step230564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step230565⟩, step230566⟩, True.intro⟩, True.intro⟩, step230567⟩, True.intro⟩, step230568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230569 : Forces 13 101 12 [1,7,0,10,0,4,9,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step324713 : Forces 13 101 13 [1,7,11,10,0,4,9,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step426768 : Forces 13 101 15 [1,7,11,10,12,4,9,0,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step426769 : Forces 13 101 15 [1,7,11,10,12,4,9,14,6,0,3,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step426770 : Forces 13 101 15 [1,7,11,10,12,4,9,0,6,14,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step391485 : Forces 13 101 14 [1,7,11,10,12,4,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step426768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426769⟩, True.intro⟩, step426770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324714 : Forces 13 101 13 [1,7,11,10,12,4,9,0,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step391485
  decide +kernel

theorem step324715 : Forces 13 101 13 [1,7,11,10,0,4,9,12,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step324716 : Forces 13 101 13 [1,7,11,10,0,4,9,0,6,12,3,2] [] Required := by
  refine collision 2 4 8 11 21 ?_
  decide +kernel

theorem step230570 : Forces 13 101 12 [1,7,11,10,0,4,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step324713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324714⟩, True.intro⟩, True.intro⟩, step324715⟩, True.intro⟩, step324716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324717 : Forces 13 101 13 [1,7,0,10,11,4,9,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step426771 : Forces 13 101 15 [1,7,12,10,11,4,9,0,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step426772 : Forces 13 101 15 [1,7,12,10,11,4,9,14,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step426773 : Forces 13 101 15 [1,7,12,10,11,4,9,0,6,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step391486 : Forces 13 101 14 [1,7,12,10,11,4,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step426771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426772⟩, True.intro⟩, step426773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324718 : Forces 13 101 13 [1,7,12,10,11,4,9,0,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step391486
  decide +kernel

theorem step324719 : Forces 13 101 13 [1,7,0,10,11,4,9,12,6,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step324720 : Forces 13 101 13 [1,7,0,10,11,4,9,0,6,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step230571 : Forces 13 101 12 [1,7,0,10,11,4,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step324717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324718⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324719⟩, True.intro⟩, step324720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324721 : Forces 13 101 13 [1,7,0,10,0,4,9,11,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step324722 : Forces 13 101 13 [1,7,12,10,0,4,9,11,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step324723 : Forces 13 101 13 [1,7,0,10,12,4,9,11,6,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step324724 : Forces 13 101 13 [1,7,0,10,0,4,9,11,6,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step230572 : Forces 13 101 12 [1,7,0,10,0,4,9,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step324721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324722⟩, True.intro⟩, step324723⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324725 : Forces 13 101 13 [1,7,0,10,0,4,9,0,6,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step324726 : Forces 13 101 13 [1,7,12,10,0,4,9,0,6,11,3,2] [] Required := by
  refine collision 2 4 8 12 22 ?_
  decide +kernel

theorem step324727 : Forces 13 101 13 [1,7,0,10,12,4,9,0,6,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step324728 : Forces 13 101 13 [1,7,0,10,0,4,9,12,6,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step230573 : Forces 13 101 12 [1,7,0,10,0,4,9,0,6,11,3,2] [] Required := by
  refine splitGap ?_ step324725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324726⟩, True.intro⟩, step324727⟩, True.intro⟩, True.intro⟩, step324728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150933 : Forces 13 101 11 [1,7,0,10,0,4,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step230569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230570⟩, True.intro⟩, step230571⟩, True.intro⟩, True.intro⟩, step230572⟩, True.intro⟩, step230573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230574 : Forces 13 101 12 [1,7,0,0,10,4,9,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step324729 : Forces 13 101 13 [1,7,11,0,10,4,9,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step324730 : Forces 13 101 13 [1,7,11,12,10,4,9,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step324731 : Forces 13 101 13 [1,7,11,0,10,4,9,12,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step324732 : Forces 13 101 13 [1,7,11,0,10,4,9,0,6,12,3,2] [] Required := by
  refine collision 4 7 8 12 23 ?_
  decide +kernel

theorem step230575 : Forces 13 101 12 [1,7,11,0,10,4,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step324729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324730⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324731⟩, True.intro⟩, step324732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324733 : Forces 13 101 13 [1,7,0,11,10,4,9,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step324734 : Forces 13 101 13 [1,7,12,11,10,4,9,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step324735 : Forces 13 101 13 [1,7,0,11,10,4,9,12,6,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step324736 : Forces 13 101 13 [1,7,0,11,10,4,9,0,6,12,3,2] [] Required := by
  refine collision 4 7 8 12 23 ?_
  decide +kernel

theorem step230576 : Forces 13 101 12 [1,7,0,11,10,4,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step324733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324734⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324735⟩, True.intro⟩, step324736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324737 : Forces 13 101 13 [1,7,0,0,10,4,9,11,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step324738 : Forces 13 101 13 [1,7,12,0,10,4,9,11,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step324739 : Forces 13 101 13 [1,7,0,12,10,4,9,11,6,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step324740 : Forces 13 101 13 [1,7,0,0,10,4,9,11,6,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step230577 : Forces 13 101 12 [1,7,0,0,10,4,9,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step324737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324738⟩, step324739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230578 : Forces 13 101 12 [1,7,0,0,10,4,9,0,6,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step150934 : Forces 13 101 11 [1,7,0,0,10,4,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step230574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230575⟩, step230576⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230577⟩, True.intro⟩, step230578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230579 : Forces 13 101 12 [1,7,0,0,0,4,9,10,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step230580 : Forces 13 101 12 [1,7,11,0,0,4,9,10,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step324741 : Forces 13 101 13 [1,7,0,11,0,4,9,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step324742 : Forces 13 101 13 [1,7,12,11,0,4,9,10,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step324743 : Forces 13 101 13 [1,7,0,11,12,4,9,10,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step324744 : Forces 13 101 13 [1,7,0,11,0,4,9,10,6,12,3,2] [] Required := by
  refine collision 5 8 8 12 23 ?_
  decide +kernel

theorem step230581 : Forces 13 101 12 [1,7,0,11,0,4,9,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step324741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324742⟩, True.intro⟩, step324743⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324745 : Forces 13 101 13 [1,7,0,0,11,4,9,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step324746 : Forces 13 101 13 [1,7,12,0,11,4,9,10,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step324747 : Forces 13 101 13 [1,7,0,12,11,4,9,10,6,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step324748 : Forces 13 101 13 [1,7,0,0,11,4,9,10,6,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step230582 : Forces 13 101 12 [1,7,0,0,11,4,9,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step324745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324746⟩, step324747⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230583 : Forces 13 101 12 [1,7,0,0,0,4,9,10,6,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step150935 : Forces 13 101 11 [1,7,0,0,0,4,9,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step230579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230580⟩, step230581⟩, step230582⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150936 : Forces 13 101 11 [1,7,0,0,0,4,9,0,6,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step88596 : Forces 13 101 10 [1,7,0,0,0,4,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step150931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150932⟩, step150933⟩, step150934⟩, True.intro⟩, True.intro⟩, step150935⟩, True.intro⟩, step150936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150937 : Forces 13 101 11 [1,7,0,0,0,4,0,9,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step230584 : Forces 13 101 12 [1,7,10,0,0,4,0,9,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step324749 : Forces 13 101 13 [1,7,10,11,0,4,0,9,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step391487 : Forces 13 101 14 [1,7,10,11,12,4,0,9,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step391488 : Forces 13 101 14 [1,7,10,11,12,4,13,9,6,0,3,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step391489 : Forces 13 101 14 [1,7,10,11,12,4,0,9,6,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step324750 : Forces 13 101 13 [1,7,10,11,12,4,0,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step391487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391488⟩, True.intro⟩, True.intro⟩, step391489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324751 : Forces 13 101 13 [1,7,10,11,0,4,12,9,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step324752 : Forces 13 101 13 [1,7,10,11,0,4,0,9,6,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step230585 : Forces 13 101 12 [1,7,10,11,0,4,0,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step324749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324750⟩, True.intro⟩, step324751⟩, True.intro⟩, True.intro⟩, step324752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230586 : Forces 13 101 12 [1,7,10,0,11,4,0,9,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step230587 : Forces 13 101 12 [1,7,10,0,0,4,11,9,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step230588 : Forces 13 101 12 [1,7,10,0,0,4,0,9,6,11,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step150938 : Forces 13 101 11 [1,7,10,0,0,4,0,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step230584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step230585⟩, step230586⟩, True.intro⟩, step230587⟩, True.intro⟩, True.intro⟩, step230588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230589 : Forces 13 101 12 [1,7,0,10,0,4,0,9,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step324753 : Forces 13 101 13 [1,7,11,10,0,4,0,9,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step391490 : Forces 13 101 14 [1,7,11,10,12,4,0,9,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step391491 : Forces 13 101 14 [1,7,11,10,12,4,13,9,6,0,3,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step391492 : Forces 13 101 14 [1,7,11,10,12,4,0,9,6,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step324754 : Forces 13 101 13 [1,7,11,10,12,4,0,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step391490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391491⟩, True.intro⟩, True.intro⟩, step391492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324755 : Forces 13 101 13 [1,7,11,10,0,4,12,9,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step324756 : Forces 13 101 13 [1,7,11,10,0,4,0,9,6,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step230590 : Forces 13 101 12 [1,7,11,10,0,4,0,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step324753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324754⟩, True.intro⟩, step324755⟩, True.intro⟩, True.intro⟩, step324756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230591 : Forces 13 101 12 [1,7,0,10,11,4,0,9,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step230592 : Forces 13 101 12 [1,7,0,10,0,4,11,9,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step230593 : Forces 13 101 12 [1,7,0,10,0,4,0,9,6,11,3,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step150939 : Forces 13 101 11 [1,7,0,10,0,4,0,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step230589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230590⟩, True.intro⟩, step230591⟩, True.intro⟩, step230592⟩, True.intro⟩, True.intro⟩, step230593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230594 : Forces 13 101 12 [1,7,0,0,10,4,0,9,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step324757 : Forces 13 101 13 [1,7,11,0,10,4,0,9,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step391493 : Forces 13 101 14 [1,7,11,12,10,4,0,9,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step391494 : Forces 13 101 14 [1,7,11,12,10,4,13,9,6,0,3,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step391495 : Forces 13 101 14 [1,7,11,12,10,4,0,9,6,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step324758 : Forces 13 101 13 [1,7,11,12,10,4,0,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step391493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391494⟩, True.intro⟩, True.intro⟩, step391495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391496 : Forces 13 101 14 [1,7,11,0,10,4,12,9,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step391497 : Forces 13 101 14 [1,7,11,13,10,4,12,9,6,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step391498 : Forces 13 101 14 [1,7,11,0,10,4,12,9,6,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step324759 : Forces 13 101 13 [1,7,11,0,10,4,12,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step391496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step391497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324760 : Forces 13 101 13 [1,7,11,0,10,4,0,9,6,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step230595 : Forces 13 101 12 [1,7,11,0,10,4,0,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step324757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324758⟩, True.intro⟩, True.intro⟩, step324759⟩, True.intro⟩, True.intro⟩, step324760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324761 : Forces 13 101 13 [1,7,0,11,10,4,0,9,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step391499 : Forces 13 101 14 [1,7,12,11,10,4,0,9,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step448670 : Forces 13 101 17 [1,7,12,11,10,4,13,9,6,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step448671 : Forces 13 101 17 [1,7,12,11,10,4,13,9,6,16,3,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step442405 : Forces 13 101 16 [1,7,12,11,10,4,13,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step448670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426774 : Forces 13 101 15 [1,7,12,11,10,4,13,9,6,0,3,2] [] Required := by
  refine advance 7 9 ?_ step442405
  decide +kernel

theorem step391500 : Forces 13 101 14 [1,7,12,11,10,4,13,9,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step426774
  decide +kernel

theorem step391501 : Forces 13 101 14 [1,7,12,11,10,4,0,9,6,13,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step324762 : Forces 13 101 13 [1,7,12,11,10,4,0,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step391499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391500⟩, True.intro⟩, True.intro⟩, step391501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324763 : Forces 13 101 13 [1,7,0,11,10,4,12,9,6,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step324764 : Forces 13 101 13 [1,7,0,11,10,4,0,9,6,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step230596 : Forces 13 101 12 [1,7,0,11,10,4,0,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step324761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324762⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324763⟩, True.intro⟩, True.intro⟩, step324764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230597 : Forces 13 101 12 [1,7,0,0,10,4,11,9,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step230598 : Forces 13 101 12 [1,7,0,0,10,4,0,9,6,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step150940 : Forces 13 101 11 [1,7,0,0,10,4,0,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step230594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230595⟩, step230596⟩, True.intro⟩, True.intro⟩, step230597⟩, True.intro⟩, True.intro⟩, step230598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230599 : Forces 13 101 12 [1,7,0,0,0,4,10,9,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step230600 : Forces 13 101 12 [1,7,11,0,0,4,10,9,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step324765 : Forces 13 101 13 [1,7,0,11,0,4,10,9,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step324766 : Forces 13 101 13 [1,7,12,11,0,4,10,9,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step324767 : Forces 13 101 13 [1,7,0,11,12,4,10,9,6,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step324768 : Forces 13 101 13 [1,7,0,11,0,4,10,9,6,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step230601 : Forces 13 101 12 [1,7,0,11,0,4,10,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step324765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324766⟩, True.intro⟩, step324767⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230602 : Forces 13 101 12 [1,7,0,0,11,4,10,9,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step230603 : Forces 13 101 12 [1,7,0,0,0,4,10,9,6,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step150941 : Forces 13 101 11 [1,7,0,0,0,4,10,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step230599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230600⟩, step230601⟩, step230602⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150942 : Forces 13 101 11 [1,7,0,0,0,4,0,9,6,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step88597 : Forces 13 101 10 [1,7,0,0,0,4,0,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step150937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150938⟩, step150939⟩, step150940⟩, True.intro⟩, step150941⟩, True.intro⟩, True.intro⟩, step150942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88598 : Forces 13 101 10 [1,7,0,0,0,4,0,0,6,9,3,2] [] Required := by
  refine priced 3 [(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
