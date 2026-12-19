import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step63320 : Forces 13 101 10 [1,4,0,0,3,0,7,0,0,0,2,6] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step117043 : Forces 13 101 11 [1,4,9,0,3,0,7,0,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step117044 : Forces 13 101 11 [1,4,9,10,3,0,7,0,0,0,2,6] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step117045 : Forces 13 101 11 [1,4,9,0,3,10,7,0,0,0,2,6] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step186732 : Forces 13 101 12 [1,4,9,0,3,0,7,10,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step186733 : Forces 13 101 12 [1,4,9,11,3,0,7,10,0,0,2,6] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step186734 : Forces 13 101 12 [1,4,9,0,3,11,7,10,0,0,2,6] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step275119 : Forces 13 101 13 [1,4,9,0,3,0,7,10,11,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step275120 : Forces 13 101 13 [1,4,9,12,3,0,7,10,11,0,2,6] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step275121 : Forces 13 101 13 [1,4,9,0,3,12,7,10,11,0,2,6] [] Required := by
  refine priced 2 [(1,p 0xb5282908)] ?_
  decide +kernel

theorem step275122 : Forces 13 101 13 [1,4,9,0,3,0,7,10,11,12,2,6] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step186735 : Forces 13 101 12 [1,4,9,0,3,0,7,10,11,0,2,6] [] Required := by
  refine splitGap ?_ step275119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275120⟩, True.intro⟩, step275121⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186736 : Forces 13 101 12 [1,4,9,0,3,0,7,10,0,11,2,6] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step117046 : Forces 13 101 11 [1,4,9,0,3,0,7,10,0,0,2,6] [] Required := by
  refine splitGap ?_ step186732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186733⟩, True.intro⟩, step186734⟩, True.intro⟩, True.intro⟩, step186735⟩, step186736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186737 : Forces 13 101 12 [1,4,9,0,3,0,7,0,10,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step186738 : Forces 13 101 12 [1,4,9,11,3,0,7,0,10,0,2,6] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step186739 : Forces 13 101 12 [1,4,9,0,3,11,7,0,10,0,2,6] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step275123 : Forces 13 101 13 [1,4,9,0,3,0,7,11,10,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step275124 : Forces 13 101 13 [1,4,9,12,3,0,7,11,10,0,2,6] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step275125 : Forces 13 101 13 [1,4,9,0,3,12,7,11,10,0,2,6] [] Required := by
  refine priced 2 [(1,p 0xb5282908)] ?_
  decide +kernel

theorem step275126 : Forces 13 101 13 [1,4,9,0,3,0,7,11,10,12,2,6] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step186740 : Forces 13 101 12 [1,4,9,0,3,0,7,11,10,0,2,6] [] Required := by
  refine splitGap ?_ step275123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275124⟩, True.intro⟩, step275125⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186741 : Forces 13 101 12 [1,4,9,0,3,0,7,0,10,11,2,6] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step117047 : Forces 13 101 11 [1,4,9,0,3,0,7,0,10,0,2,6] [] Required := by
  refine splitGap ?_ step186737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186738⟩, True.intro⟩, step186739⟩, True.intro⟩, step186740⟩, True.intro⟩, step186741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117048 : Forces 13 101 11 [1,4,9,0,3,0,7,0,0,10,2,6] [] Required := by
  refine priced 1 [(1,p 0x99084063182108)] ?_
  decide +kernel

theorem step63321 : Forces 13 101 10 [1,4,9,0,3,0,7,0,0,0,2,6] [] Required := by
  refine splitGap ?_ step117043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117044⟩, True.intro⟩, step117045⟩, True.intro⟩, step117046⟩, step117047⟩, step117048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63322 : Forces 13 101 10 [1,4,0,9,3,0,7,0,0,0,2,6] [] Required := by
  refine priced 10000 [(556,p 0x32cae4a0e4c831439882c518828c2),(555,p 0x32cae4a0e44831439882c518828c2),(556,p 0x174c8420318c)] ?_
  decide +kernel

theorem step63323 : Forces 13 101 10 [1,4,0,0,3,9,7,0,0,0,2,6] [] Required := by
  refine priced 10005 [(455,p 0x32cb25a0e25061282913c618830c2),(454,p 0xcae990838d1c318818c2),(455,p 0xca6990838b1c318818c2),(454,p 0xca6890838b1c318818c2)] ?_
  decide +kernel

theorem step117049 : Forces 13 101 11 [1,4,0,0,3,0,7,9,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step186742 : Forces 13 101 12 [1,4,10,0,3,0,7,9,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step186743 : Forces 13 101 12 [1,4,10,11,3,0,7,9,0,0,2,6] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step186744 : Forces 13 101 12 [1,4,10,0,3,11,7,9,0,0,2,6] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step275127 : Forces 13 101 13 [1,4,10,0,3,0,7,9,11,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step275128 : Forces 13 101 13 [1,4,10,12,3,0,7,9,11,0,2,6] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step275129 : Forces 13 101 13 [1,4,10,0,3,12,7,9,11,0,2,6] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step275130 : Forces 13 101 13 [1,4,10,0,3,0,7,9,11,12,2,6] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step186745 : Forces 13 101 12 [1,4,10,0,3,0,7,9,11,0,2,6] [] Required := by
  refine splitGap ?_ step275127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275128⟩, True.intro⟩, step275129⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186746 : Forces 13 101 12 [1,4,10,0,3,0,7,9,0,11,2,6] [] Required := by
  refine priced 2 [(1,p 0x264a503463142908)] ?_
  decide +kernel

theorem step117050 : Forces 13 101 11 [1,4,10,0,3,0,7,9,0,0,2,6] [] Required := by
  refine splitGap ?_ step186742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186743⟩, True.intro⟩, step186744⟩, True.intro⟩, True.intro⟩, step186745⟩, step186746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117051 : Forces 13 101 11 [1,4,0,10,3,0,7,9,0,0,2,6] [] Required := by
  refine priced 20 [(1,p 0x1964c4a05a4e448314418834518828c2),(1,p 0x1964c4a04a4e448314418834518828c2)] ?_
  decide +kernel

theorem step117052 : Forces 13 101 11 [1,4,0,0,3,10,7,9,0,0,2,6] [] Required := by
  refine priced 10002 [(513,p 0x1964c4a05a4e252612929134618830c2),(256,p 0x32b92940d1c318818c2),(1026,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step117053 : Forces 13 101 11 [1,4,0,0,3,0,7,9,10,0,2,6] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c992628f34518828c2)] ?_
  decide +kernel

theorem step186747 : Forces 13 101 12 [1,4,0,0,3,0,7,9,0,10,2,6] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step186748 : Forces 13 101 12 [1,4,11,0,3,0,7,9,0,10,2,6] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step186749 : Forces 13 101 12 [1,4,0,11,3,0,7,9,0,10,2,6] [] Required := by
  refine priced 9997 [(357,p 0x64c4a05a4e4c8314418834518828c2),(714,p 0x64b4a04a4e44831439882c518828c2),(358,p 0x318c)] ?_
  decide +kernel

theorem step186750 : Forces 13 101 12 [1,4,0,0,3,11,7,9,0,10,2,6] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step186751 : Forces 13 101 12 [1,4,0,0,3,0,7,9,11,10,2,6] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step117054 : Forces 13 101 11 [1,4,0,0,3,0,7,9,0,10,2,6] [] Required := by
  refine splitGap ?_ step186747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186748⟩, step186749⟩, True.intro⟩, step186750⟩, True.intro⟩, True.intro⟩, step186751⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63324 : Forces 13 101 10 [1,4,0,0,3,0,7,9,0,0,2,6] [] Required := by
  refine splitGap ?_ step117049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117050⟩, step117051⟩, True.intro⟩, step117052⟩, True.intro⟩, True.intro⟩, step117053⟩, step117054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117055 : Forces 13 101 11 [1,4,0,0,3,0,7,0,9,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step186752 : Forces 13 101 12 [1,4,10,0,3,0,7,0,9,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step186753 : Forces 13 101 12 [1,4,10,11,3,0,7,0,9,0,2,6] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step186754 : Forces 13 101 12 [1,4,10,0,3,11,7,0,9,0,2,6] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step275131 : Forces 13 101 13 [1,4,10,0,3,0,7,11,9,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step275132 : Forces 13 101 13 [1,4,10,12,3,0,7,11,9,0,2,6] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step275133 : Forces 13 101 13 [1,4,10,0,3,12,7,11,9,0,2,6] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step275134 : Forces 13 101 13 [1,4,10,0,3,0,7,11,9,12,2,6] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step186755 : Forces 13 101 12 [1,4,10,0,3,0,7,11,9,0,2,6] [] Required := by
  refine splitGap ?_ step275131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275132⟩, True.intro⟩, step275133⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186756 : Forces 13 101 12 [1,4,10,0,3,0,7,0,9,11,2,6] [] Required := by
  refine priced 9999 [(588,p 0x264a0e3c731468a41852082902),(2353,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step117056 : Forces 13 101 11 [1,4,10,0,3,0,7,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step186752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186753⟩, True.intro⟩, step186754⟩, True.intro⟩, step186755⟩, True.intro⟩, step186756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117057 : Forces 13 101 11 [1,4,0,10,3,0,7,0,9,0,2,6] [] Required := by
  refine priced 10002 [(513,p 0x193149324a0e4c831439882c518828c2),(513,p 0x1931492e4a0e44831439882c518828c2),(256,p 0x192d4926420e3c731431881c318818c2)] ?_
  decide +kernel

theorem step186757 : Forces 13 101 12 [1,4,0,0,3,10,7,0,9,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step275135 : Forces 13 101 13 [1,4,11,0,3,10,7,0,9,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step275136 : Forces 13 101 13 [1,4,11,12,3,10,7,0,9,0,2,6] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step275137 : Forces 13 101 13 [1,4,11,0,3,10,7,12,9,0,2,6] [] Required := by
  refine priced 2 [(1,p 0xb5282908)] ?_
  decide +kernel

theorem step275138 : Forces 13 101 13 [1,4,11,0,3,10,7,0,9,12,2,6] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step186758 : Forces 13 101 12 [1,4,11,0,3,10,7,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step275135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275136⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275137⟩, True.intro⟩, step275138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186759 : Forces 13 101 12 [1,4,0,11,3,10,7,0,9,0,2,6] [] Required := by
  refine priced 9996 [(253,p 0xc98a4992d07128309414420834618830c2),(506,p 0x64c524b928389418420a34518828c2),(633,p 0x192d4926420e1c318818c2)] ?_
  decide +kernel

theorem step186760 : Forces 13 101 12 [1,4,0,0,3,10,7,11,9,0,2,6] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step186761 : Forces 13 101 12 [1,4,0,0,3,10,7,0,9,11,2,6] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step117058 : Forces 13 101 11 [1,4,0,0,3,10,7,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step186757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186758⟩, step186759⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186760⟩, True.intro⟩, step186761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117059 : Forces 13 101 11 [1,4,0,0,3,0,7,10,9,0,2,6] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c992628f34518828c2)] ?_
  decide +kernel

theorem step117060 : Forces 13 101 11 [1,4,0,0,3,0,7,0,9,10,2,6] [] Required := by
  refine priced 10000 [(476,p 0x64b41c990628f2c518828c2),(1429,p 0x4c841c78e628b24318818c2)] ?_
  decide +kernel

theorem step63325 : Forces 13 101 10 [1,4,0,0,3,0,7,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step117055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117056⟩, step117057⟩, True.intro⟩, step117058⟩, True.intro⟩, step117059⟩, True.intro⟩, step117060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117061 : Forces 13 101 11 [1,4,0,0,3,0,7,0,0,9,2,6] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step117062 : Forces 13 101 11 [1,4,10,0,3,0,7,0,0,9,2,6] [] Required := by
  refine priced 1 [(1,p 0x99084063182108)] ?_
  decide +kernel

theorem step117063 : Forces 13 101 11 [1,4,0,10,3,0,7,0,0,9,2,6] [] Required := by
  refine priced 9 [(1,p 0xcae4a0e44731439882c518828c2),(1,p 0x4c8420318c),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step117064 : Forces 13 101 11 [1,4,0,0,3,10,7,0,0,9,2,6] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step117065 : Forces 13 101 11 [1,4,0,0,3,0,7,10,0,9,2,6] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step117066 : Forces 13 101 11 [1,4,0,0,3,0,7,0,10,9,2,6] [] Required := by
  refine priced 10000 [(476,p 0x64b41c990628f2c518828c2),(1429,p 0x4c841c78e628b24318818c2)] ?_
  decide +kernel

theorem step63326 : Forces 13 101 10 [1,4,0,0,3,0,7,0,0,9,2,6] [] Required := by
  refine splitGap ?_ step117061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117062⟩, step117063⟩, True.intro⟩, step117064⟩, True.intro⟩, step117065⟩, step117066⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29743 : Forces 13 101 9 [1,4,0,0,3,0,7,0,0,0,2,6] [] Required := by
  refine splitGap ?_ step63320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63321⟩, step63322⟩, True.intro⟩, step63323⟩, True.intro⟩, step63324⟩, step63325⟩, step63326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13689 : Forces 13 101 8 [1,4,0,0,3,0,7,0,0,0,2,6] [] Required := by
  refine advance 10 12 ?_ step29743
  decide +kernel

theorem step63327 : Forces 13 101 10 [1,4,0,0,3,0,0,7,0,0,2,6] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step63328 : Forces 13 101 10 [1,4,9,0,3,0,0,7,0,0,2,6] [] Required := by
  refine priced 9998 [(833,p 0x32c96941344831468c41852082902),(1667,p 0x2e99294113463142108)] ?_
  decide +kernel

theorem step63329 : Forces 13 101 10 [1,4,0,9,3,0,0,7,0,0,2,6] [] Required := by
  refine priced 10005 [(152,p 0x32c9894174c8314418834618830c2),(454,p 0x32c9894134c831439882c518828c2),(455,p 0x32c96941344831439882c518828c2),(303,p 0x2d4a1e318c)] ?_
  decide +kernel

theorem step117067 : Forces 13 101 11 [1,4,0,0,3,9,0,7,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step117068 : Forces 13 101 11 [1,4,10,0,3,9,0,7,0,0,2,6] [] Required := by
  refine priced 10003 [(455,p 0x1964c4a0a92730939478c41862083102),(227,p 0x1964c4a0990730839468c41852082902),(909,p 0xca64a504473982908),(682,p 0x5494a439ce)] ?_
  decide +kernel

theorem step117069 : Forces 13 101 11 [1,4,0,10,3,9,0,7,0,0,2,6] [] Required := by
  refine priced 10000 [(333,p 0x1964c4a0b92730839441c834518828c2),(667,p 0x1964c4a0990730839441c834518828c2)] ?_
  decide +kernel

theorem step117070 : Forces 13 101 11 [1,4,0,0,3,9,10,7,0,0,2,6] [] Required := by
  refine priced 10002 [(513,p 0x1964c4a05a4e252612929134618830c2),(256,p 0x32b92940d1c318818c2),(1026,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step117071 : Forces 13 101 11 [1,4,0,0,3,9,0,7,10,0,2,6] [] Required := by
  refine priced 9999 [(598,p 0x19314918a41724e612728f34618830c2),(171,p 0x19314918a41324e610728d2c518828c2),(342,p 0xc96a4911ce60e728b1c318818c2),(86,p 0xb52839ce1c318818c2)] ?_
  decide +kernel

theorem step117072 : Forces 13 101 11 [1,4,0,0,3,9,0,7,0,10,2,6] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step63330 : Forces 13 101 10 [1,4,0,0,3,9,0,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step117067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117068⟩, step117069⟩, True.intro⟩, True.intro⟩, step117070⟩, True.intro⟩, step117071⟩, step117072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117073 : Forces 13 101 11 [1,4,0,0,3,0,9,7,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step186762 : Forces 13 101 12 [1,4,10,0,3,0,9,7,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step186763 : Forces 13 101 12 [1,4,10,11,3,0,9,7,0,0,2,6] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step186764 : Forces 13 101 12 [1,4,10,0,3,11,9,7,0,0,2,6] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step186765 : Forces 13 101 12 [1,4,10,0,3,0,9,7,11,0,2,6] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e4c931478c41852082902)] ?_
  decide +kernel

theorem step186766 : Forces 13 101 12 [1,4,10,0,3,0,9,7,0,11,2,6] [] Required := by
  refine priced 4 [(1,p 0x264a503c63142908),(1,p 0x99294063182908)] ?_
  decide +kernel

theorem step117074 : Forces 13 101 11 [1,4,10,0,3,0,9,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step186762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186763⟩, True.intro⟩, step186764⟩, True.intro⟩, True.intro⟩, step186765⟩, step186766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117075 : Forces 13 101 11 [1,4,0,10,3,0,9,7,0,0,2,6] [] Required := by
  refine priced 20 [(1,p 0x1964c4a05a4e448314418834518828c2),(1,p 0x1964c4a04a4e448314418834518828c2)] ?_
  decide +kernel

theorem step117076 : Forces 13 101 11 [1,4,0,0,3,10,9,7,0,0,2,6] [] Required := by
  refine priced 10002 [(513,p 0x1964c4a05a4e252612929134618830c2),(256,p 0x32b92940d1c318818c2),(1026,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step117077 : Forces 13 101 11 [1,4,0,0,3,0,9,7,10,0,2,6] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c992628f34518828c2)] ?_
  decide +kernel

theorem step186767 : Forces 13 101 12 [1,4,0,0,3,0,9,7,0,10,2,6] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step186768 : Forces 13 101 12 [1,4,11,0,3,0,9,7,0,10,2,6] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step186769 : Forces 13 101 12 [1,4,0,11,3,0,9,7,0,10,2,6] [] Required := by
  refine priced 9997 [(357,p 0x64c4a05a4e4c8314418834518828c2),(714,p 0x64b4a04a4e44831439882c518828c2),(358,p 0x318c)] ?_
  decide +kernel

theorem step186770 : Forces 13 101 12 [1,4,0,0,3,11,9,7,0,10,2,6] [] Required := by
  refine priced 20 [(1,p 0x64c4a05a4e252612929134518828c2),(3,p 0x992940b1c318818c2),(1,p 0x25291618c6)] ?_
  decide +kernel

theorem step186771 : Forces 13 101 12 [1,4,0,0,3,0,9,7,11,10,2,6] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step117078 : Forces 13 101 11 [1,4,0,0,3,0,9,7,0,10,2,6] [] Required := by
  refine splitGap ?_ step186767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186768⟩, step186769⟩, True.intro⟩, step186770⟩, True.intro⟩, True.intro⟩, step186771⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63331 : Forces 13 101 10 [1,4,0,0,3,0,9,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step117073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117074⟩, step117075⟩, True.intro⟩, step117076⟩, True.intro⟩, True.intro⟩, step117077⟩, step117078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63332 : Forces 13 101 10 [1,4,0,0,3,0,0,7,9,0,2,6] [] Required := by
  refine priced 9 [(1,p 0x326292314826992628d2c518828c2)] ?_
  decide +kernel

theorem step117079 : Forces 13 101 11 [1,4,0,0,3,0,0,7,0,9,2,6] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step117080 : Forces 13 101 11 [1,4,10,0,3,0,0,7,0,9,2,6] [] Required := by
  refine priced 10000 [(769,p 0xc98941344831468a41852082902),(1539,p 0x99294113c63142908)] ?_
  decide +kernel

theorem step117081 : Forces 13 101 11 [1,4,0,10,3,0,0,7,0,9,2,6] [] Required := by
  refine priced 9996 [(345,p 0xc989417448314418834518828c2),(345,p 0xc989413448314418834518828c2),(344,p 0xc98941344831441882c518828c2)] ?_
  decide +kernel

theorem step275139 : Forces 13 101 13 [1,4,0,0,3,10,0,7,0,9,2,6] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step275140 : Forces 13 101 13 [1,4,12,0,3,10,0,7,0,9,2,6] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step275141 : Forces 13 101 13 [1,4,0,12,3,10,0,7,0,9,2,6] [] Required := by
  refine priced 1 [(1,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step409907 : Forces 13 101 15 [1,4,0,0,3,10,12,7,0,9,2,6] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step409908 : Forces 13 101 15 [1,4,14,0,3,10,12,7,0,9,2,6] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step409909 : Forces 13 101 15 [1,4,0,14,3,10,12,7,0,9,2,6] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step409910 : Forces 13 101 15 [1,4,0,0,3,10,12,7,14,9,2,6] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step361040 : Forces 13 101 14 [1,4,0,0,3,10,12,7,0,9,2,6] [] Required := by
  refine splitGap ?_ step409907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409908⟩, step409909⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275142 : Forces 13 101 13 [1,4,0,0,3,10,12,7,0,9,2,6] [] Required := by
  refine advance 4 6 ?_ step361040
  decide +kernel

theorem step275143 : Forces 13 101 13 [1,4,0,0,3,10,0,7,12,9,2,6] [] Required := by
  refine priced 10002 [(75,p 0x1524e610728f34518828c2),(298,p 0x1524e610728f2c518828c2),(75,p 0x1324e610728f2c518828c2),(74,p 0x1320e610728f2c518828c2),(299,p 0x1320e610728d2c518828c2),(75,p 0x1120e610728d2c518818c2),(149,p 0x111ce60e728d1c318818c2),(373,p 0x111ce60e728b1c318818c2),(149,p 0x78e730b1c318818c2),(75,p 0x39ce)] ?_
  decide +kernel

theorem step186772 : Forces 13 101 12 [1,4,0,0,3,10,0,7,0,9,2,6] [] Required := by
  refine splitGap ?_ step275139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275140⟩, step275141⟩, True.intro⟩, True.intro⟩, step275142⟩, True.intro⟩, step275143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117082 : Forces 13 101 11 [1,4,0,0,3,10,0,7,0,9,2,6] [] Required := by
  refine advance 9 11 ?_ step186772
  decide +kernel

theorem step117083 : Forces 13 101 11 [1,4,0,0,3,0,10,7,0,9,2,6] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step117084 : Forces 13 101 11 [1,4,0,0,3,0,0,7,10,9,2,6] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step63333 : Forces 13 101 10 [1,4,0,0,3,0,0,7,0,9,2,6] [] Required := by
  refine splitGap ?_ step117079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117080⟩, step117081⟩, True.intro⟩, step117082⟩, step117083⟩, True.intro⟩, step117084⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29744 : Forces 13 101 9 [1,4,0,0,3,0,0,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step63327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63328⟩, step63329⟩, True.intro⟩, step63330⟩, step63331⟩, True.intro⟩, step63332⟩, step63333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13690 : Forces 13 101 8 [1,4,0,0,3,0,0,7,0,0,2,6] [] Required := by
  refine advance 10 12 ?_ step29744
  decide +kernel

theorem step63334 : Forces 13 101 10 [1,4,0,0,3,0,0,0,7,0,2,6] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step117085 : Forces 13 101 11 [1,4,9,0,3,0,0,0,7,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step117086 : Forces 13 101 11 [1,4,9,10,3,0,0,0,7,0,2,6] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step117087 : Forces 13 101 11 [1,4,9,0,3,10,0,0,7,0,2,6] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step186773 : Forces 13 101 12 [1,4,9,0,3,0,10,0,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step186774 : Forces 13 101 12 [1,4,9,11,3,0,10,0,7,0,2,6] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step186775 : Forces 13 101 12 [1,4,9,0,3,11,10,0,7,0,2,6] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step275144 : Forces 13 101 13 [1,4,9,0,3,0,10,11,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step275145 : Forces 13 101 13 [1,4,9,12,3,0,10,11,7,0,2,6] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step445400 : Forces 13 101 17 [1,4,9,0,3,12,10,11,7,0,2,6] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445401 : Forces 13 101 17 [1,4,9,16,3,12,10,11,7,0,2,6] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step445402 : Forces 13 101 17 [1,4,9,0,3,12,10,11,7,16,2,6] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step434769 : Forces 13 101 16 [1,4,9,0,3,12,10,11,7,0,2,6] [] Required := by
  refine splitGap ?_ step445400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409911 : Forces 13 101 15 [1,4,9,0,3,12,10,11,7,0,2,6] [] Required := by
  refine advance 4 6 ?_ step434769
  decide +kernel

theorem step361041 : Forces 13 101 14 [1,4,9,0,3,12,10,11,7,0,2,6] [] Required := by
  refine advance 0 3 ?_ step409911
  decide +kernel

theorem step275146 : Forces 13 101 13 [1,4,9,0,3,12,10,11,7,0,2,6] [] Required := by
  refine advance 1 3 ?_ step361041
  decide +kernel

theorem step275147 : Forces 13 101 13 [1,4,9,0,3,0,10,11,7,12,2,6] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step186776 : Forces 13 101 12 [1,4,9,0,3,0,10,11,7,0,2,6] [] Required := by
  refine splitGap ?_ step275144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275145⟩, True.intro⟩, step275146⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186777 : Forces 13 101 12 [1,4,9,0,3,0,10,0,7,11,2,6] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step117088 : Forces 13 101 11 [1,4,9,0,3,0,10,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step186773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186774⟩, True.intro⟩, step186775⟩, True.intro⟩, step186776⟩, True.intro⟩, step186777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117089 : Forces 13 101 11 [1,4,9,0,3,0,0,10,7,0,2,6] [] Required := by
  refine priced 10 [(1,p 0x19314916a4134c831468a41852082902),(1,p 0x16a50f3463142108)] ?_
  decide +kernel

theorem step117090 : Forces 13 101 11 [1,4,9,0,3,0,0,0,7,10,2,6] [] Required := by
  refine priced 10000 [(294,p 0x6554c931478c41852082902),(294,p 0x5d344831478a41852082902),(294,p 0x5d344831468a41852082902),(589,p 0x4d13c73142908)] ?_
  decide +kernel

theorem step63335 : Forces 13 101 10 [1,4,9,0,3,0,0,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step117085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117086⟩, True.intro⟩, step117087⟩, step117088⟩, step117089⟩, True.intro⟩, step117090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63336 : Forces 13 101 10 [1,4,0,9,3,0,0,0,7,0,2,6] [] Required := by
  refine priced 10000 [(741,p 0x3262926534c831439882c518828c2),(370,p 0x3262925d344731439882c518828c2),(185,p 0x2d4a1e318c),(556,p 0x1e318c)] ?_
  decide +kernel

theorem step63337 : Forces 13 101 10 [1,4,0,0,3,9,0,0,7,0,2,6] [] Required := by
  refine priced 10003 [(667,p 0x32629265524e612728f34618830c2),(666,p 0x325a924d11ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step117091 : Forces 13 101 11 [1,4,0,0,3,0,9,0,7,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step186778 : Forces 13 101 12 [1,4,10,0,3,0,9,0,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step186779 : Forces 13 101 12 [1,4,10,11,3,0,9,0,7,0,2,6] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step186780 : Forces 13 101 12 [1,4,10,0,3,11,9,0,7,0,2,6] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step186781 : Forces 13 101 12 [1,4,10,0,3,0,9,11,7,0,2,6] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e4c931478c41852082902)] ?_
  decide +kernel

theorem step186782 : Forces 13 101 12 [1,4,10,0,3,0,9,0,7,11,2,6] [] Required := by
  refine priced 9999 [(588,p 0x264a0e3c731468a41852082902),(2353,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step117092 : Forces 13 101 11 [1,4,10,0,3,0,9,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step186778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186779⟩, True.intro⟩, step186780⟩, True.intro⟩, step186781⟩, True.intro⟩, step186782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117093 : Forces 13 101 11 [1,4,0,10,3,0,9,0,7,0,2,6] [] Required := by
  refine priced 10002 [(513,p 0x193149324a0e4c831439882c518828c2),(513,p 0x1931492e4a0e44831439882c518828c2),(256,p 0x192d4926420e3c731431881c318818c2)] ?_
  decide +kernel

theorem step186783 : Forces 13 101 12 [1,4,0,0,3,10,9,0,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step275148 : Forces 13 101 13 [1,4,11,0,3,10,9,0,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step275149 : Forces 13 101 13 [1,4,11,12,3,10,9,0,7,0,2,6] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step275150 : Forces 13 101 13 [1,4,11,0,3,10,9,12,7,0,2,6] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step275151 : Forces 13 101 13 [1,4,11,0,3,10,9,0,7,12,2,6] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step186784 : Forces 13 101 12 [1,4,11,0,3,10,9,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step275148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275149⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275150⟩, True.intro⟩, step275151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186785 : Forces 13 101 12 [1,4,0,11,3,10,9,0,7,0,2,6] [] Required := by
  refine priced 9996 [(253,p 0xc98a4992d07128309414420834618830c2),(506,p 0x64c524b928389418420a34518828c2),(633,p 0x192d4926420e1c318818c2)] ?_
  decide +kernel

theorem step186786 : Forces 13 101 12 [1,4,0,0,3,10,9,11,7,0,2,6] [] Required := by
  refine priced 20 [(1,p 0x326292314816a38f2c518828c2),(1,p 0x19314918a40f2c518828c2)] ?_
  decide +kernel

theorem step186787 : Forces 13 101 12 [1,4,0,0,3,10,9,0,7,11,2,6] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step117094 : Forces 13 101 11 [1,4,0,0,3,10,9,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step186783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186784⟩, step186785⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186786⟩, True.intro⟩, step186787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117095 : Forces 13 101 11 [1,4,0,0,3,0,9,10,7,0,2,6] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c992628f34518828c2)] ?_
  decide +kernel

theorem step117096 : Forces 13 101 11 [1,4,0,0,3,0,9,0,7,10,2,6] [] Required := by
  refine priced 10000 [(476,p 0x64b41c990628f2c518828c2),(1429,p 0x4c841c78e628b24318818c2)] ?_
  decide +kernel

theorem step63338 : Forces 13 101 10 [1,4,0,0,3,0,9,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step117091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117092⟩, step117093⟩, True.intro⟩, step117094⟩, True.intro⟩, step117095⟩, True.intro⟩, step117096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63339 : Forces 13 101 10 [1,4,0,0,3,0,0,9,7,0,2,6] [] Required := by
  refine priced 9 [(1,p 0x326292314826992628d2c518828c2)] ?_
  decide +kernel

theorem step63340 : Forces 13 101 10 [1,4,0,0,3,0,0,0,7,9,2,6] [] Required := by
  refine priced 10002 [(75,p 0xcaa990628f34518828c2),(298,p 0xcaa990628f2c518828c2),(75,p 0xca6990628f2c518828c2),(74,p 0xca6890628f2c518828c2),(299,p 0xca6890628d2c518828c2),(75,p 0xaa2890628d2c518818c2),(149,p 0x9a278e628d1c318818c2),(373,p 0x8a278e628b1c318818c2),(149,p 0x89e78c628b1c318818c2),(75,p 0x39ce)] ?_
  decide +kernel

theorem step29745 : Forces 13 101 9 [1,4,0,0,3,0,0,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step63334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63335⟩, step63336⟩, True.intro⟩, step63337⟩, step63338⟩, step63339⟩, True.intro⟩, step63340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13691 : Forces 13 101 8 [1,4,0,0,3,0,0,0,7,0,2,6] [] Required := by
  refine advance 10 12 ?_ step29745
  decide +kernel

theorem step13692 : Forces 13 101 8 [1,4,0,0,3,0,0,0,0,7,2,6] [] Required := by
  refine priced 10003 [(667,p 0x32ca6890628f2c518828c2),(666,p 0x2e9a278c628b1c318818c2),(667,p 0x2a8a278c628b1c318818c2),(667,p 0x113c63182108)] ?_
  decide +kernel

end Pure13L101
