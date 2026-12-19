import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step88716 : Forces 13 101 10 [1,6,8,0,0,0,4,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a278a41852082902),(1,p 0x6594c941c89e68841842082102),(1,p 0x6534c841c79a2908)] ?_
  decide +kernel

theorem step151095 : Forces 13 101 11 [1,6,8,9,0,0,4,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4d11ca40a51852882942),(1,p 0x6594c941c89e3148),(1,p 0x6534c841c79a2948)] ?_
  decide +kernel

theorem step230745 : Forces 13 101 12 [1,6,8,9,10,0,4,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step230746 : Forces 13 101 12 [1,6,8,9,10,11,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step230747 : Forces 13 101 12 [1,6,8,9,10,0,4,11,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step325026 : Forces 13 101 13 [1,6,8,9,10,0,4,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step325027 : Forces 13 101 13 [1,6,8,9,10,12,4,0,11,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step325028 : Forces 13 101 13 [1,6,8,9,10,0,4,12,11,0,3,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step325029 : Forces 13 101 13 [1,6,8,9,10,0,4,0,11,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step230748 : Forces 13 101 12 [1,6,8,9,10,0,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step325026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325027⟩, True.intro⟩, step325028⟩, True.intro⟩, step325029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230749 : Forces 13 101 12 [1,6,8,9,10,0,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step151096 : Forces 13 101 11 [1,6,8,9,10,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step230745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230746⟩, True.intro⟩, step230747⟩, step230748⟩, step230749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151097 : Forces 13 101 11 [1,6,8,9,0,10,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step151098 : Forces 13 101 11 [1,6,8,9,0,0,4,10,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step230750 : Forces 13 101 12 [1,6,8,9,0,0,4,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step325030 : Forces 13 101 13 [1,6,8,9,11,0,4,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step325031 : Forces 13 101 13 [1,6,8,9,11,12,4,0,10,0,3,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step391699 : Forces 13 101 14 [1,6,8,9,11,0,4,12,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step391700 : Forces 13 101 14 [1,6,8,9,11,13,4,12,10,0,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step391701 : Forces 13 101 14 [1,6,8,9,11,0,4,12,10,13,3,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step325032 : Forces 13 101 13 [1,6,8,9,11,0,4,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step391699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391700⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325033 : Forces 13 101 13 [1,6,8,9,11,0,4,0,10,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step230751 : Forces 13 101 12 [1,6,8,9,11,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step325030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325031⟩, True.intro⟩, step325032⟩, True.intro⟩, step325033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230752 : Forces 13 101 12 [1,6,8,9,0,11,4,0,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step230753 : Forces 13 101 12 [1,6,8,9,0,0,4,11,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step230754 : Forces 13 101 12 [1,6,8,9,0,0,4,0,10,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step151099 : Forces 13 101 11 [1,6,8,9,0,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step230750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230751⟩, step230752⟩, True.intro⟩, step230753⟩, True.intro⟩, step230754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151100 : Forces 13 101 11 [1,6,8,9,0,0,4,0,0,10,3,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step88717 : Forces 13 101 10 [1,6,8,9,0,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step151095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151096⟩, step151097⟩, True.intro⟩, step151098⟩, step151099⟩, step151100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151101 : Forces 13 101 11 [1,6,8,0,9,0,4,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step230755 : Forces 13 101 12 [1,6,8,10,9,0,4,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step230756 : Forces 13 101 12 [1,6,8,10,9,11,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step230757 : Forces 13 101 12 [1,6,8,10,9,0,4,11,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step325034 : Forces 13 101 13 [1,6,8,10,9,0,4,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step325035 : Forces 13 101 13 [1,6,8,10,9,12,4,0,11,0,3,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step325036 : Forces 13 101 13 [1,6,8,10,9,0,4,12,11,0,3,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step325037 : Forces 13 101 13 [1,6,8,10,9,0,4,0,11,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step230758 : Forces 13 101 12 [1,6,8,10,9,0,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step325034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325035⟩, True.intro⟩, step325036⟩, True.intro⟩, step325037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230759 : Forces 13 101 12 [1,6,8,10,9,0,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step151102 : Forces 13 101 11 [1,6,8,10,9,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step230755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230756⟩, True.intro⟩, step230757⟩, step230758⟩, step230759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151103 : Forces 13 101 11 [1,6,8,0,9,10,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step151104 : Forces 13 101 11 [1,6,8,0,9,0,4,10,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step230760 : Forces 13 101 12 [1,6,8,0,9,0,4,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step325038 : Forces 13 101 13 [1,6,8,11,9,0,4,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step325039 : Forces 13 101 13 [1,6,8,11,9,12,4,0,10,0,3,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step325040 : Forces 13 101 13 [1,6,8,11,9,0,4,12,10,0,3,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step325041 : Forces 13 101 13 [1,6,8,11,9,0,4,0,10,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step230761 : Forces 13 101 12 [1,6,8,11,9,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step325038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325039⟩, True.intro⟩, step325040⟩, True.intro⟩, step325041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230762 : Forces 13 101 12 [1,6,8,0,9,11,4,0,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step230763 : Forces 13 101 12 [1,6,8,0,9,0,4,11,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step230764 : Forces 13 101 12 [1,6,8,0,9,0,4,0,10,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step151105 : Forces 13 101 11 [1,6,8,0,9,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step230760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step230761⟩, True.intro⟩, step230762⟩, True.intro⟩, step230763⟩, True.intro⟩, step230764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151106 : Forces 13 101 11 [1,6,8,0,9,0,4,0,0,10,3,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step88718 : Forces 13 101 10 [1,6,8,0,9,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step151101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151102⟩, True.intro⟩, step151103⟩, True.intro⟩, step151104⟩, step151105⟩, step151106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151107 : Forces 13 101 11 [1,6,8,0,0,9,4,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062278a41852082902),(1,p 0x32ca64a0e21061e68841842082102),(1,p 0x194d321071a2908)] ?_
  decide +kernel

theorem step230765 : Forces 13 101 12 [1,6,8,10,0,9,4,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step230766 : Forces 13 101 12 [1,6,8,10,11,9,4,0,0,0,3,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step230767 : Forces 13 101 12 [1,6,8,10,0,9,4,11,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step325042 : Forces 13 101 13 [1,6,8,10,0,9,4,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step325043 : Forces 13 101 13 [1,6,8,10,12,9,4,0,11,0,3,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step325044 : Forces 13 101 13 [1,6,8,10,0,9,4,12,11,0,3,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step325045 : Forces 13 101 13 [1,6,8,10,0,9,4,0,11,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step230768 : Forces 13 101 12 [1,6,8,10,0,9,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step325042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325043⟩, True.intro⟩, True.intro⟩, step325044⟩, True.intro⟩, step325045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230769 : Forces 13 101 12 [1,6,8,10,0,9,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step151108 : Forces 13 101 11 [1,6,8,10,0,9,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step230765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230766⟩, True.intro⟩, True.intro⟩, step230767⟩, step230768⟩, step230769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230770 : Forces 13 101 12 [1,6,8,0,10,9,4,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19659250712830841478a41852082902),(1,p 0xcb2992838841868841842082102),(1,p 0x6534c841c2908)] ?_
  decide +kernel

theorem step230771 : Forces 13 101 12 [1,6,8,11,10,9,4,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step230772 : Forces 13 101 12 [1,6,8,0,10,9,4,11,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step325046 : Forces 13 101 13 [1,6,8,0,10,9,4,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step448675 : Forces 13 101 17 [1,6,8,12,10,9,4,0,11,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step448676 : Forces 13 101 17 [1,6,8,12,10,9,4,16,11,0,3,2] [] Required := by
  refine collision 0 4 7 9 27 ?_
  decide +kernel

theorem step448677 : Forces 13 101 17 [1,6,8,12,10,9,4,0,11,16,3,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step442446 : Forces 13 101 16 [1,6,8,12,10,9,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step448675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448676⟩, True.intro⟩, step448677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426883 : Forces 13 101 15 [1,6,8,12,10,9,4,0,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step442446
  decide +kernel

theorem step391702 : Forces 13 101 14 [1,6,8,12,10,9,4,0,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step426883
  decide +kernel

theorem step325047 : Forces 13 101 13 [1,6,8,12,10,9,4,0,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step391702
  decide +kernel

theorem step325048 : Forces 13 101 13 [1,6,8,0,10,9,4,12,11,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step325049 : Forces 13 101 13 [1,6,8,0,10,9,4,0,11,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step230773 : Forces 13 101 12 [1,6,8,0,10,9,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step325046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step325047⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325048⟩, True.intro⟩, step325049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230774 : Forces 13 101 12 [1,6,8,0,10,9,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step151109 : Forces 13 101 11 [1,6,8,0,10,9,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step230770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step230771⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230772⟩, step230773⟩, step230774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151110 : Forces 13 101 11 [1,6,8,0,0,9,4,10,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step230775 : Forces 13 101 12 [1,6,8,0,0,9,4,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step325050 : Forces 13 101 13 [1,6,8,11,0,9,4,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step325051 : Forces 13 101 13 [1,6,8,11,12,9,4,0,10,0,3,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step325052 : Forces 13 101 13 [1,6,8,11,0,9,4,12,10,0,3,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step325053 : Forces 13 101 13 [1,6,8,11,0,9,4,0,10,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step230776 : Forces 13 101 12 [1,6,8,11,0,9,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step325050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325051⟩, True.intro⟩, True.intro⟩, step325052⟩, True.intro⟩, step325053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325054 : Forces 13 101 13 [1,6,8,0,11,9,4,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step325055 : Forces 13 101 13 [1,6,8,12,11,9,4,0,10,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step325056 : Forces 13 101 13 [1,6,8,0,11,9,4,12,10,0,3,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step325057 : Forces 13 101 13 [1,6,8,0,11,9,4,0,10,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step230777 : Forces 13 101 12 [1,6,8,0,11,9,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step325054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step325055⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325056⟩, True.intro⟩, step325057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230778 : Forces 13 101 12 [1,6,8,0,0,9,4,11,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step230779 : Forces 13 101 12 [1,6,8,0,0,9,4,0,10,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step151111 : Forces 13 101 11 [1,6,8,0,0,9,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step230775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step230776⟩, step230777⟩, True.intro⟩, True.intro⟩, step230778⟩, True.intro⟩, step230779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151112 : Forces 13 101 11 [1,6,8,0,0,9,4,0,0,10,3,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step88719 : Forces 13 101 10 [1,6,8,0,0,9,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step151107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151108⟩, step151109⟩, True.intro⟩, True.intro⟩, step151110⟩, step151111⟩, step151112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151113 : Forces 13 101 11 [1,6,8,0,0,0,4,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a278a41852082902),(1,p 0x32c92940949c89e68841842082102),(1,p 0x194c94a079a2908)] ?_
  decide +kernel

theorem step230780 : Forces 13 101 12 [1,6,8,10,0,0,4,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step325058 : Forces 13 101 13 [1,6,8,10,11,0,4,9,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step325059 : Forces 13 101 13 [1,6,8,10,11,12,4,9,0,0,3,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step325060 : Forces 13 101 13 [1,6,8,10,11,0,4,9,12,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step325061 : Forces 13 101 13 [1,6,8,10,11,0,4,9,0,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step230781 : Forces 13 101 12 [1,6,8,10,11,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step325058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325059⟩, True.intro⟩, True.intro⟩, step325060⟩, step325061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230782 : Forces 13 101 12 [1,6,8,10,0,11,4,9,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step230783 : Forces 13 101 12 [1,6,8,10,0,0,4,9,11,0,3,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step230784 : Forces 13 101 12 [1,6,8,10,0,0,4,9,0,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step151114 : Forces 13 101 11 [1,6,8,10,0,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step230780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230781⟩, step230782⟩, True.intro⟩, True.intro⟩, step230783⟩, step230784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230785 : Forces 13 101 12 [1,6,8,0,10,0,4,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step325062 : Forces 13 101 13 [1,6,8,11,10,0,4,9,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step325063 : Forces 13 101 13 [1,6,8,11,10,12,4,9,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step325064 : Forces 13 101 13 [1,6,8,11,10,0,4,9,12,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step325065 : Forces 13 101 13 [1,6,8,11,10,0,4,9,0,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step230786 : Forces 13 101 12 [1,6,8,11,10,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step325062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325063⟩, True.intro⟩, True.intro⟩, step325064⟩, step325065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230787 : Forces 13 101 12 [1,6,8,0,10,11,4,9,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step325066 : Forces 13 101 13 [1,6,8,0,10,0,4,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step325067 : Forces 13 101 13 [1,6,8,12,10,0,4,9,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step325068 : Forces 13 101 13 [1,6,8,0,10,12,4,9,11,0,3,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step325069 : Forces 13 101 13 [1,6,8,0,10,0,4,9,11,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step230788 : Forces 13 101 12 [1,6,8,0,10,0,4,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step325066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step325067⟩, True.intro⟩, step325068⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230789 : Forces 13 101 12 [1,6,8,0,10,0,4,9,0,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step151115 : Forces 13 101 11 [1,6,8,0,10,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step230785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step230786⟩, True.intro⟩, step230787⟩, True.intro⟩, True.intro⟩, step230788⟩, step230789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151116 : Forces 13 101 11 [1,6,8,0,0,10,4,9,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step230790 : Forces 13 101 12 [1,6,8,0,0,0,4,9,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a278a41852082902),(1,p 0x64c52489e68841842082102),(1,p 0xc52879a2908)] ?_
  decide +kernel

theorem step230791 : Forces 13 101 12 [1,6,8,11,0,0,4,9,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step325070 : Forces 13 101 13 [1,6,8,0,11,0,4,9,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step325071 : Forces 13 101 13 [1,6,8,12,11,0,4,9,10,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step325072 : Forces 13 101 13 [1,6,8,0,11,12,4,9,10,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step325073 : Forces 13 101 13 [1,6,8,0,11,0,4,9,10,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step230792 : Forces 13 101 12 [1,6,8,0,11,0,4,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step325070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step325071⟩, True.intro⟩, step325072⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230793 : Forces 13 101 12 [1,6,8,0,0,11,4,9,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step230794 : Forces 13 101 12 [1,6,8,0,0,0,4,9,10,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step151117 : Forces 13 101 11 [1,6,8,0,0,0,4,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step230790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step230791⟩, step230792⟩, step230793⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151118 : Forces 13 101 11 [1,6,8,0,0,0,4,9,0,10,3,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step88720 : Forces 13 101 10 [1,6,8,0,0,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step151113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151114⟩, step151115⟩, step151116⟩, True.intro⟩, True.intro⟩, step151117⟩, step151118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151119 : Forces 13 101 11 [1,6,8,0,0,0,4,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step230795 : Forces 13 101 12 [1,6,8,10,0,0,4,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step325074 : Forces 13 101 13 [1,6,8,10,11,0,4,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step391703 : Forces 13 101 14 [1,6,8,10,11,12,4,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step391704 : Forces 13 101 14 [1,6,8,10,11,12,4,13,9,0,3,2] [] Required := by
  refine collision 2 5 5 8 29 ?_
  decide +kernel

theorem step391705 : Forces 13 101 14 [1,6,8,10,11,12,4,0,9,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step325075 : Forces 13 101 13 [1,6,8,10,11,12,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step391703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391704⟩, True.intro⟩, step391705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325076 : Forces 13 101 13 [1,6,8,10,11,0,4,12,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step325077 : Forces 13 101 13 [1,6,8,10,11,0,4,0,9,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step230796 : Forces 13 101 12 [1,6,8,10,11,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step325074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325075⟩, True.intro⟩, step325076⟩, True.intro⟩, step325077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230797 : Forces 13 101 12 [1,6,8,10,0,11,4,0,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step230798 : Forces 13 101 12 [1,6,8,10,0,0,4,11,9,0,3,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step230799 : Forces 13 101 12 [1,6,8,10,0,0,4,0,9,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step151120 : Forces 13 101 11 [1,6,8,10,0,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step230795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230796⟩, step230797⟩, True.intro⟩, step230798⟩, True.intro⟩, step230799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230800 : Forces 13 101 12 [1,6,8,0,10,0,4,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step325078 : Forces 13 101 13 [1,6,8,11,10,0,4,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step325079 : Forces 13 101 13 [1,6,8,11,10,12,4,0,9,0,3,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step325080 : Forces 13 101 13 [1,6,8,11,10,0,4,12,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step325081 : Forces 13 101 13 [1,6,8,11,10,0,4,0,9,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step230801 : Forces 13 101 12 [1,6,8,11,10,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step325078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325079⟩, True.intro⟩, step325080⟩, True.intro⟩, step325081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230802 : Forces 13 101 12 [1,6,8,0,10,11,4,0,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step230803 : Forces 13 101 12 [1,6,8,0,10,0,4,11,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step230804 : Forces 13 101 12 [1,6,8,0,10,0,4,0,9,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step151121 : Forces 13 101 11 [1,6,8,0,10,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step230800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step230801⟩, True.intro⟩, step230802⟩, True.intro⟩, step230803⟩, True.intro⟩, step230804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151122 : Forces 13 101 11 [1,6,8,0,0,10,4,0,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step151123 : Forces 13 101 11 [1,6,8,0,0,0,4,10,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step151124 : Forces 13 101 11 [1,6,8,0,0,0,4,0,9,10,3,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step88721 : Forces 13 101 10 [1,6,8,0,0,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step151119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151120⟩, step151121⟩, step151122⟩, True.intro⟩, step151123⟩, True.intro⟩, step151124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88722 : Forces 13 101 10 [1,6,8,0,0,0,4,0,0,9,3,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step42786 : Forces 13 101 9 [1,6,8,0,0,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step88716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step88717⟩, step88718⟩, step88719⟩, True.intro⟩, step88720⟩, step88721⟩, step88722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88723 : Forces 13 101 10 [1,6,0,8,0,0,4,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step151125 : Forces 13 101 11 [1,6,9,8,0,0,4,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4d11ca40a51852882942),(1,p 0x6594c941c89e3148),(1,p 0x6534c841c79a2948)] ?_
  decide +kernel

theorem step230805 : Forces 13 101 12 [1,6,9,8,10,0,4,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step230806 : Forces 13 101 12 [1,6,9,8,10,11,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step230807 : Forces 13 101 12 [1,6,9,8,10,0,4,11,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step325082 : Forces 13 101 13 [1,6,9,8,10,0,4,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step325083 : Forces 13 101 13 [1,6,9,8,10,12,4,0,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step325084 : Forces 13 101 13 [1,6,9,8,10,0,4,12,11,0,3,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step325085 : Forces 13 101 13 [1,6,9,8,10,0,4,0,11,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step230808 : Forces 13 101 12 [1,6,9,8,10,0,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step325082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325083⟩, True.intro⟩, step325084⟩, True.intro⟩, step325085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230809 : Forces 13 101 12 [1,6,9,8,10,0,4,0,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step151126 : Forces 13 101 11 [1,6,9,8,10,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step230805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230806⟩, True.intro⟩, step230807⟩, step230808⟩, step230809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230810 : Forces 13 101 12 [1,6,9,8,0,10,4,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step230811 : Forces 13 101 12 [1,6,9,8,11,10,4,0,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x6594c941c420c),(1,p 0x6554c941c420c)] ?_
  decide +kernel

theorem step230812 : Forces 13 101 12 [1,6,9,8,0,10,4,11,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step325086 : Forces 13 101 13 [1,6,9,8,0,10,4,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step325087 : Forces 13 101 13 [1,6,9,8,12,10,4,0,11,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step325088 : Forces 13 101 13 [1,6,9,8,0,10,4,12,11,0,3,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step325089 : Forces 13 101 13 [1,6,9,8,0,10,4,0,11,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step230813 : Forces 13 101 12 [1,6,9,8,0,10,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step325086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325087⟩, True.intro⟩, True.intro⟩, step325088⟩, True.intro⟩, step325089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230814 : Forces 13 101 12 [1,6,9,8,0,10,4,0,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step151127 : Forces 13 101 11 [1,6,9,8,0,10,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step230810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230811⟩, True.intro⟩, True.intro⟩, step230812⟩, step230813⟩, step230814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230815 : Forces 13 101 12 [1,6,9,8,0,0,4,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step325090 : Forces 13 101 13 [1,6,9,8,11,0,4,10,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step325091 : Forces 13 101 13 [1,6,9,8,11,12,4,10,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step391706 : Forces 13 101 14 [1,6,9,8,11,0,4,10,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step391707 : Forces 13 101 14 [1,6,9,8,11,13,4,10,12,0,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step391708 : Forces 13 101 14 [1,6,9,8,11,0,4,10,12,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step325092 : Forces 13 101 13 [1,6,9,8,11,0,4,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step391706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391707⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325093 : Forces 13 101 13 [1,6,9,8,11,0,4,10,0,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step230816 : Forces 13 101 12 [1,6,9,8,11,0,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step325090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325091⟩, True.intro⟩, True.intro⟩, step325092⟩, step325093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230817 : Forces 13 101 12 [1,6,9,8,0,11,4,10,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step325094 : Forces 13 101 13 [1,6,9,8,0,0,4,10,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step391709 : Forces 13 101 14 [1,6,9,8,12,0,4,10,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step391710 : Forces 13 101 14 [1,6,9,8,12,13,4,10,11,0,3,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step391711 : Forces 13 101 14 [1,6,9,8,12,0,4,10,11,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step325095 : Forces 13 101 13 [1,6,9,8,12,0,4,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step391709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391710⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325096 : Forces 13 101 13 [1,6,9,8,0,12,4,10,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step325097 : Forces 13 101 13 [1,6,9,8,0,0,4,10,11,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step230818 : Forces 13 101 12 [1,6,9,8,0,0,4,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step325094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325095⟩, step325096⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230819 : Forces 13 101 12 [1,6,9,8,0,0,4,10,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step151128 : Forces 13 101 11 [1,6,9,8,0,0,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step230815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230816⟩, step230817⟩, True.intro⟩, True.intro⟩, step230818⟩, step230819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230820 : Forces 13 101 12 [1,6,9,8,0,0,4,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step325098 : Forces 13 101 13 [1,6,9,8,11,0,4,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step325099 : Forces 13 101 13 [1,6,9,8,11,12,4,0,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step325100 : Forces 13 101 13 [1,6,9,8,11,0,4,12,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step325101 : Forces 13 101 13 [1,6,9,8,11,0,4,0,10,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step230821 : Forces 13 101 12 [1,6,9,8,11,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step325098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325099⟩, True.intro⟩, step325100⟩, True.intro⟩, step325101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230822 : Forces 13 101 12 [1,6,9,8,0,11,4,0,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step230823 : Forces 13 101 12 [1,6,9,8,0,0,4,11,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step230824 : Forces 13 101 12 [1,6,9,8,0,0,4,0,10,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step151129 : Forces 13 101 11 [1,6,9,8,0,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step230820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230821⟩, step230822⟩, True.intro⟩, step230823⟩, True.intro⟩, step230824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151130 : Forces 13 101 11 [1,6,9,8,0,0,4,0,0,10,3,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step88724 : Forces 13 101 10 [1,6,9,8,0,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step151125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151126⟩, step151127⟩, True.intro⟩, step151128⟩, step151129⟩, step151130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151131 : Forces 13 101 11 [1,6,0,8,9,0,4,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step151132 : Forces 13 101 11 [1,6,10,8,9,0,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step230825 : Forces 13 101 12 [1,6,0,8,9,10,4,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step230826 : Forces 13 101 12 [1,6,11,8,9,10,4,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step325102 : Forces 13 101 13 [1,6,0,8,9,10,4,11,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step325103 : Forces 13 101 13 [1,6,12,8,9,10,4,11,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step325104 : Forces 13 101 13 [1,6,0,8,9,10,4,11,12,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step325105 : Forces 13 101 13 [1,6,0,8,9,10,4,11,0,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step230827 : Forces 13 101 12 [1,6,0,8,9,10,4,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step325102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325104⟩, step325105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325106 : Forces 13 101 13 [1,6,0,8,9,10,4,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step325107 : Forces 13 101 13 [1,6,12,8,9,10,4,0,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step325108 : Forces 13 101 13 [1,6,0,8,9,10,4,12,11,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step325109 : Forces 13 101 13 [1,6,0,8,9,10,4,0,11,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step230828 : Forces 13 101 12 [1,6,0,8,9,10,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step325106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325108⟩, True.intro⟩, step325109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230829 : Forces 13 101 12 [1,6,0,8,9,10,4,0,0,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step151133 : Forces 13 101 11 [1,6,0,8,9,10,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step230825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230827⟩, step230828⟩, step230829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230830 : Forces 13 101 12 [1,6,0,8,9,0,4,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step230831 : Forces 13 101 12 [1,6,11,8,9,0,4,10,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step325110 : Forces 13 101 13 [1,6,0,8,9,11,4,10,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step325111 : Forces 13 101 13 [1,6,12,8,9,11,4,10,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step391712 : Forces 13 101 14 [1,6,0,8,9,11,4,10,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step391713 : Forces 13 101 14 [1,6,13,8,9,11,4,10,12,0,3,2] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step391714 : Forces 13 101 14 [1,6,0,8,9,11,4,10,12,13,3,2] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step325112 : Forces 13 101 13 [1,6,0,8,9,11,4,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step391712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325113 : Forces 13 101 13 [1,6,0,8,9,11,4,10,0,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step230832 : Forces 13 101 12 [1,6,0,8,9,11,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step325110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325111⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325112⟩, step325113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325114 : Forces 13 101 13 [1,6,0,8,9,0,4,10,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step391715 : Forces 13 101 14 [1,6,12,8,9,0,4,10,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step391716 : Forces 13 101 14 [1,6,12,8,9,13,4,10,11,0,3,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step391717 : Forces 13 101 14 [1,6,12,8,9,0,4,10,11,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step325115 : Forces 13 101 13 [1,6,12,8,9,0,4,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step391715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325116 : Forces 13 101 13 [1,6,0,8,9,12,4,10,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step325117 : Forces 13 101 13 [1,6,0,8,9,0,4,10,11,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step230833 : Forces 13 101 12 [1,6,0,8,9,0,4,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step325114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325115⟩, True.intro⟩, True.intro⟩, step325116⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230834 : Forces 13 101 12 [1,6,0,8,9,0,4,10,0,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step151134 : Forces 13 101 11 [1,6,0,8,9,0,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step230830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230831⟩, True.intro⟩, True.intro⟩, step230832⟩, True.intro⟩, True.intro⟩, step230833⟩, step230834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230835 : Forces 13 101 12 [1,6,0,8,9,0,4,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step230836 : Forces 13 101 12 [1,6,11,8,9,0,4,0,10,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step325118 : Forces 13 101 13 [1,6,0,8,9,11,4,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step325119 : Forces 13 101 13 [1,6,12,8,9,11,4,0,10,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step391718 : Forces 13 101 14 [1,6,0,8,9,11,4,12,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step391719 : Forces 13 101 14 [1,6,13,8,9,11,4,12,10,0,3,2] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step391720 : Forces 13 101 14 [1,6,0,8,9,11,4,12,10,13,3,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step325120 : Forces 13 101 13 [1,6,0,8,9,11,4,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step391718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325121 : Forces 13 101 13 [1,6,0,8,9,11,4,0,10,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step230837 : Forces 13 101 12 [1,6,0,8,9,11,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step325118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325120⟩, True.intro⟩, step325121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325122 : Forces 13 101 13 [1,6,0,8,9,0,4,11,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step391721 : Forces 13 101 14 [1,6,12,8,9,0,4,11,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step391722 : Forces 13 101 14 [1,6,12,8,9,13,4,11,10,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step391723 : Forces 13 101 14 [1,6,12,8,9,0,4,11,10,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step325123 : Forces 13 101 13 [1,6,12,8,9,0,4,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step391721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391722⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325124 : Forces 13 101 13 [1,6,0,8,9,12,4,11,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step325125 : Forces 13 101 13 [1,6,0,8,9,0,4,11,10,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step230838 : Forces 13 101 12 [1,6,0,8,9,0,4,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step325122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325123⟩, True.intro⟩, True.intro⟩, step325124⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325126 : Forces 13 101 13 [1,6,0,8,9,0,4,0,10,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step325127 : Forces 13 101 13 [1,6,12,8,9,0,4,0,10,11,3,2] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step325128 : Forces 13 101 13 [1,6,0,8,9,12,4,0,10,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step325129 : Forces 13 101 13 [1,6,0,8,9,0,4,12,10,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step230839 : Forces 13 101 12 [1,6,0,8,9,0,4,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step325126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325127⟩, True.intro⟩, True.intro⟩, step325128⟩, True.intro⟩, step325129⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151135 : Forces 13 101 11 [1,6,0,8,9,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step230835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230836⟩, True.intro⟩, True.intro⟩, step230837⟩, True.intro⟩, step230838⟩, True.intro⟩, step230839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230840 : Forces 13 101 12 [1,6,0,8,9,0,4,0,0,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step230841 : Forces 13 101 12 [1,6,11,8,9,0,4,0,0,10,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step230842 : Forces 13 101 12 [1,6,0,8,9,11,4,0,0,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step230843 : Forces 13 101 12 [1,6,0,8,9,0,4,11,0,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step325130 : Forces 13 101 13 [1,6,0,8,9,0,4,0,11,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step325131 : Forces 13 101 13 [1,6,12,8,9,0,4,0,11,10,3,2] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step325132 : Forces 13 101 13 [1,6,0,8,9,12,4,0,11,10,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step426884 : Forces 13 101 15 [1,6,0,8,9,0,4,12,11,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step426885 : Forces 13 101 15 [1,6,14,8,9,0,4,12,11,10,3,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step426886 : Forces 13 101 15 [1,6,0,8,9,14,4,12,11,10,3,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step391724 : Forces 13 101 14 [1,6,0,8,9,0,4,12,11,10,3,2] [] Required := by
  refine splitGap ?_ step426884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426885⟩, True.intro⟩, True.intro⟩, step426886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325133 : Forces 13 101 13 [1,6,0,8,9,0,4,12,11,10,3,2] [] Required := by
  refine advance 9 11 ?_ step391724
  decide +kernel

theorem step230844 : Forces 13 101 12 [1,6,0,8,9,0,4,0,11,10,3,2] [] Required := by
  refine splitGap ?_ step325130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325131⟩, True.intro⟩, True.intro⟩, step325132⟩, True.intro⟩, step325133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151136 : Forces 13 101 11 [1,6,0,8,9,0,4,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step230840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230841⟩, True.intro⟩, True.intro⟩, step230842⟩, True.intro⟩, step230843⟩, step230844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88725 : Forces 13 101 10 [1,6,0,8,9,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step151131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151132⟩, True.intro⟩, True.intro⟩, step151133⟩, True.intro⟩, step151134⟩, step151135⟩, step151136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151137 : Forces 13 101 11 [1,6,0,8,0,9,4,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step230845 : Forces 13 101 12 [1,6,10,8,0,9,4,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step230846 : Forces 13 101 12 [1,6,10,8,11,9,4,0,0,0,3,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step230847 : Forces 13 101 12 [1,6,10,8,0,9,4,11,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step325134 : Forces 13 101 13 [1,6,10,8,0,9,4,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step325135 : Forces 13 101 13 [1,6,10,8,12,9,4,0,11,0,3,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step325136 : Forces 13 101 13 [1,6,10,8,0,9,4,12,11,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step325137 : Forces 13 101 13 [1,6,10,8,0,9,4,0,11,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step230848 : Forces 13 101 12 [1,6,10,8,0,9,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step325134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325135⟩, True.intro⟩, True.intro⟩, step325136⟩, True.intro⟩, step325137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230849 : Forces 13 101 12 [1,6,10,8,0,9,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step151138 : Forces 13 101 11 [1,6,10,8,0,9,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step230845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230846⟩, True.intro⟩, True.intro⟩, step230847⟩, step230848⟩, step230849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230850 : Forces 13 101 12 [1,6,0,8,10,9,4,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step230851 : Forces 13 101 12 [1,6,11,8,10,9,4,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step325138 : Forces 13 101 13 [1,6,0,8,10,9,4,11,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step325139 : Forces 13 101 13 [1,6,12,8,10,9,4,11,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step325140 : Forces 13 101 13 [1,6,0,8,10,9,4,11,12,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step325141 : Forces 13 101 13 [1,6,0,8,10,9,4,11,0,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step230852 : Forces 13 101 12 [1,6,0,8,10,9,4,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step325138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325139⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325140⟩, step325141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325142 : Forces 13 101 13 [1,6,0,8,10,9,4,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step325143 : Forces 13 101 13 [1,6,12,8,10,9,4,0,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step325144 : Forces 13 101 13 [1,6,0,8,10,9,4,12,11,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step325145 : Forces 13 101 13 [1,6,0,8,10,9,4,0,11,12,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step230853 : Forces 13 101 12 [1,6,0,8,10,9,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step325142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325144⟩, True.intro⟩, step325145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325146 : Forces 13 101 13 [1,6,0,8,10,9,4,0,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step325147 : Forces 13 101 13 [1,6,12,8,10,9,4,0,0,11,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step325148 : Forces 13 101 13 [1,6,0,8,10,9,4,12,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step325149 : Forces 13 101 13 [1,6,0,8,10,9,4,0,12,11,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step230854 : Forces 13 101 12 [1,6,0,8,10,9,4,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step325146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325148⟩, step325149⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151139 : Forces 13 101 11 [1,6,0,8,10,9,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step230850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230852⟩, step230853⟩, step230854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230855 : Forces 13 101 12 [1,6,0,8,0,9,4,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step325150 : Forces 13 101 13 [1,6,11,8,0,9,4,10,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step325151 : Forces 13 101 13 [1,6,11,8,12,9,4,10,0,0,3,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step325152 : Forces 13 101 13 [1,6,11,8,0,9,4,10,12,0,3,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step325153 : Forces 13 101 13 [1,6,11,8,0,9,4,10,0,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step230856 : Forces 13 101 12 [1,6,11,8,0,9,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step325150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325151⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325152⟩, step325153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325154 : Forces 13 101 13 [1,6,0,8,11,9,4,10,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step325155 : Forces 13 101 13 [1,6,12,8,11,9,4,10,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step442447 : Forces 13 101 16 [1,6,0,8,11,9,4,10,12,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442448 : Forces 13 101 16 [1,6,15,8,11,9,4,10,12,0,3,2] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step442449 : Forces 13 101 16 [1,6,0,8,11,9,4,10,12,15,3,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step426887 : Forces 13 101 15 [1,6,0,8,11,9,4,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step442447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442448⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391725 : Forces 13 101 14 [1,6,0,8,11,9,4,10,12,0,3,2] [] Required := by
  refine advance 6 8 ?_ step426887
  decide +kernel

theorem step325156 : Forces 13 101 13 [1,6,0,8,11,9,4,10,12,0,3,2] [] Required := by
  refine advance 5 7 ?_ step391725
  decide +kernel

theorem step448678 : Forces 13 101 17 [1,6,0,8,11,9,4,10,0,12,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448679 : Forces 13 101 17 [1,6,16,8,11,9,4,10,0,12,3,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step448680 : Forces 13 101 17 [1,6,0,8,11,9,4,10,16,12,3,2] [] Required := by
  refine collision 3 6 8 10 28 ?_
  decide +kernel

theorem step442450 : Forces 13 101 16 [1,6,0,8,11,9,4,10,0,12,3,2] [] Required := by
  refine splitGap ?_ step448678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448680⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426888 : Forces 13 101 15 [1,6,0,8,11,9,4,10,0,12,3,2] [] Required := by
  refine advance 9 11 ?_ step442450
  decide +kernel

theorem step391726 : Forces 13 101 14 [1,6,0,8,11,9,4,10,0,12,3,2] [] Required := by
  refine advance 6 8 ?_ step426888
  decide +kernel

theorem step325157 : Forces 13 101 13 [1,6,0,8,11,9,4,10,0,12,3,2] [] Required := by
  refine advance 5 7 ?_ step391726
  decide +kernel

theorem step230857 : Forces 13 101 12 [1,6,0,8,11,9,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step325154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325156⟩, step325157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325158 : Forces 13 101 13 [1,6,0,8,0,9,4,10,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step442451 : Forces 13 101 16 [1,6,12,8,0,9,4,10,11,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step442452 : Forces 13 101 16 [1,6,12,8,15,9,4,10,11,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step442453 : Forces 13 101 16 [1,6,12,8,0,9,4,10,11,15,3,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step426889 : Forces 13 101 15 [1,6,12,8,0,9,4,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step442451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442452⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391727 : Forces 13 101 14 [1,6,12,8,0,9,4,10,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step426889
  decide +kernel

theorem step325159 : Forces 13 101 13 [1,6,12,8,0,9,4,10,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step391727
  decide +kernel

theorem step325160 : Forces 13 101 13 [1,6,0,8,12,9,4,10,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step325161 : Forces 13 101 13 [1,6,0,8,0,9,4,10,11,12,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step230858 : Forces 13 101 12 [1,6,0,8,0,9,4,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step325158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325159⟩, True.intro⟩, step325160⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230859 : Forces 13 101 12 [1,6,0,8,0,9,4,10,0,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step151140 : Forces 13 101 11 [1,6,0,8,0,9,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step230855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230856⟩, True.intro⟩, step230857⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230858⟩, step230859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230860 : Forces 13 101 12 [1,6,0,8,0,9,4,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step325162 : Forces 13 101 13 [1,6,11,8,0,9,4,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step325163 : Forces 13 101 13 [1,6,11,8,12,9,4,0,10,0,3,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step325164 : Forces 13 101 13 [1,6,11,8,0,9,4,12,10,0,3,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step325165 : Forces 13 101 13 [1,6,11,8,0,9,4,0,10,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step230861 : Forces 13 101 12 [1,6,11,8,0,9,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step325162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325163⟩, True.intro⟩, True.intro⟩, step325164⟩, True.intro⟩, step325165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325166 : Forces 13 101 13 [1,6,0,8,11,9,4,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step325167 : Forces 13 101 13 [1,6,12,8,11,9,4,0,10,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step426890 : Forces 13 101 15 [1,6,0,8,11,9,4,12,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426891 : Forces 13 101 15 [1,6,14,8,11,9,4,12,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step426892 : Forces 13 101 15 [1,6,0,8,11,9,4,12,10,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step391728 : Forces 13 101 14 [1,6,0,8,11,9,4,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step426890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426891⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325168 : Forces 13 101 13 [1,6,0,8,11,9,4,12,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step391728
  decide +kernel

theorem step426893 : Forces 13 101 15 [1,6,0,8,11,9,4,0,10,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step426894 : Forces 13 101 15 [1,6,14,8,11,9,4,0,10,12,3,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step426895 : Forces 13 101 15 [1,6,0,8,11,9,4,14,10,12,3,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step391729 : Forces 13 101 14 [1,6,0,8,11,9,4,0,10,12,3,2] [] Required := by
  refine splitGap ?_ step426893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325169 : Forces 13 101 13 [1,6,0,8,11,9,4,0,10,12,3,2] [] Required := by
  refine advance 5 7 ?_ step391729
  decide +kernel

theorem step230862 : Forces 13 101 12 [1,6,0,8,11,9,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step325166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325167⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325168⟩, True.intro⟩, step325169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325170 : Forces 13 101 13 [1,6,0,8,0,9,4,11,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step426896 : Forces 13 101 15 [1,6,12,8,0,9,4,11,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step426897 : Forces 13 101 15 [1,6,12,8,14,9,4,11,10,0,3,2] [] Required := by
  refine collision 2 5 5 9 34 ?_
  decide +kernel

theorem step426898 : Forces 13 101 15 [1,6,12,8,0,9,4,11,10,14,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step391730 : Forces 13 101 14 [1,6,12,8,0,9,4,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step426896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426897⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325171 : Forces 13 101 13 [1,6,12,8,0,9,4,11,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step391730
  decide +kernel

theorem step325172 : Forces 13 101 13 [1,6,0,8,12,9,4,11,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step325173 : Forces 13 101 13 [1,6,0,8,0,9,4,11,10,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step230863 : Forces 13 101 12 [1,6,0,8,0,9,4,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step325170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325171⟩, True.intro⟩, step325172⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325174 : Forces 13 101 13 [1,6,0,8,0,9,4,0,10,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step325175 : Forces 13 101 13 [1,6,12,8,0,9,4,0,10,11,3,2] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step325176 : Forces 13 101 13 [1,6,0,8,12,9,4,0,10,11,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step325177 : Forces 13 101 13 [1,6,0,8,0,9,4,12,10,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step230864 : Forces 13 101 12 [1,6,0,8,0,9,4,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step325174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325175⟩, True.intro⟩, step325176⟩, True.intro⟩, True.intro⟩, step325177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151141 : Forces 13 101 11 [1,6,0,8,0,9,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step230860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230861⟩, True.intro⟩, step230862⟩, True.intro⟩, True.intro⟩, step230863⟩, True.intro⟩, step230864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151142 : Forces 13 101 11 [1,6,0,8,0,9,4,0,0,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step88726 : Forces 13 101 10 [1,6,0,8,0,9,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step151137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151138⟩, True.intro⟩, step151139⟩, True.intro⟩, True.intro⟩, step151140⟩, step151141⟩, step151142⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
