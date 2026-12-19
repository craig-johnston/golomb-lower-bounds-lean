import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25742 : Forces 13 101 9 [1,4,0,0,2,0,6,0,7,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step56697 : Forces 13 101 10 [1,4,8,0,2,0,6,0,7,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step56698 : Forces 13 101 10 [1,4,8,9,2,0,6,0,7,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step56699 : Forces 13 101 10 [1,4,8,0,2,9,6,0,7,0,0,3] [] Required := by
  refine priced 9999 [(714,p 0x32c98a497290712830941478e41862083102),(715,p 0x655294926420e),(1071,p 0xcaa5292)] ?_
  decide +kernel

theorem step56700 : Forces 13 101 10 [1,4,8,0,2,0,6,9,7,0,0,3] [] Required := by
  refine priced 11 [(1,p 0x32c98a48c5205a8e4c931478c41852082902)] ?_
  decide +kernel

theorem step108838 : Forces 13 101 11 [1,4,8,0,2,0,6,0,7,9,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step108839 : Forces 13 101 11 [1,4,8,10,2,0,6,0,7,9,0,3] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step108840 : Forces 13 101 11 [1,4,8,0,2,10,6,0,7,9,0,3] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step108841 : Forces 13 101 11 [1,4,8,0,2,0,6,10,7,9,0,3] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step108842 : Forces 13 101 11 [1,4,8,0,2,0,6,0,7,9,10,3] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step56701 : Forces 13 101 10 [1,4,8,0,2,0,6,0,7,9,0,3] [] Required := by
  refine splitGap ?_ step108838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108839⟩, True.intro⟩, step108840⟩, True.intro⟩, step108841⟩, True.intro⟩, True.intro⟩, step108842⟩, True.intro⟩
  decide +kernel

theorem step56702 : Forces 13 101 10 [1,4,8,0,2,0,6,0,7,0,9,3] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step25743 : Forces 13 101 9 [1,4,8,0,2,0,6,0,7,0,0,3] [] Required := by
  refine splitGap ?_ step56697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56698⟩, True.intro⟩, step56699⟩, True.intro⟩, step56700⟩, True.intro⟩, step56701⟩, step56702⟩, True.intro⟩
  decide +kernel

theorem step25744 : Forces 13 101 9 [1,4,0,8,2,0,6,0,7,0,0,3] [] Required := by
  refine priced 10002 [(128,p 0x659314932620e54a31449883c718838c2),(257,p 0x659314932520e4c831439882c518828c2),(384,p 0x65931492a520e44831439882c518828c2),(257,p 0x65931492a4a0e44831439882c518828c2),(769,p 0x2e5294)] ?_
  decide +kernel

theorem step25745 : Forces 13 101 9 [1,4,0,0,2,8,6,0,7,0,0,3] [] Required := by
  refine priced 9999 [(345,p 0x659314932620e29061482913c718838c2),(172,p 0x659314932520e250612828f3c618830c2),(604,p 0x1964a524990838b1c318818c2),(258,p 0x659294910840b1c318818c2)] ?_
  decide +kernel

theorem step25746 : Forces 13 101 9 [1,4,0,0,2,0,6,8,7,0,0,3] [] Required := by
  refine priced 9998 [(85,p 0x659314918a40c51ca94628f34518828c2),(84,p 0x659314918a40b51c992628f34518828c2),(678,p 0x659314918a40a51c992628f34518828c2),(85,p 0x659314918a40a51c890628b2c518828c2),(254,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step56703 : Forces 13 101 10 [1,4,0,0,2,0,6,0,7,8,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step108843 : Forces 13 101 11 [1,4,9,0,2,0,6,0,7,8,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step108844 : Forces 13 101 11 [1,4,9,10,2,0,6,0,7,8,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step108845 : Forces 13 101 11 [1,4,9,0,2,10,6,0,7,8,0,3] [] Required := by
  refine priced 10004 [(394,p 0x19316a18b499310714830a41488e41872083902),(1102,p 0x3262d44c841c2908),(551,p 0x64b5a82908)] ?_
  decide +kernel

theorem step108846 : Forces 13 101 11 [1,4,9,0,2,0,6,10,7,8,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step108847 : Forces 13 101 11 [1,4,9,0,2,0,6,0,7,8,10,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step56704 : Forces 13 101 10 [1,4,9,0,2,0,6,0,7,8,0,3] [] Required := by
  refine splitGap ?_ step108843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108844⟩, True.intro⟩, step108845⟩, True.intro⟩, step108846⟩, True.intro⟩, True.intro⟩, step108847⟩, True.intro⟩
  decide +kernel

theorem step56705 : Forces 13 101 10 [1,4,0,9,2,0,6,0,7,8,0,3] [] Required := by
  refine priced 9999 [(81,p 0x3262d4316932620e54a31449883c718838c2),(569,p 0x3262d43169324a0e4c831439882c518828c2),(407,p 0x3262d431692a4a0e44831439882c518828c2)] ?_
  decide +kernel

theorem step56706 : Forces 13 101 10 [1,4,0,0,2,9,6,0,7,8,0,3] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step56707 : Forces 13 101 10 [1,4,0,0,2,0,6,9,7,8,0,3] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step108848 : Forces 13 101 11 [1,4,0,0,2,0,6,0,7,8,9,3] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step108849 : Forces 13 101 11 [1,4,10,0,2,0,6,0,7,8,9,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step108850 : Forces 13 101 11 [1,4,0,10,2,0,6,0,7,8,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step108851 : Forces 13 101 11 [1,4,0,0,2,10,6,0,7,8,9,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step108852 : Forces 13 101 11 [1,4,0,0,2,0,6,10,7,8,9,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step56708 : Forces 13 101 10 [1,4,0,0,2,0,6,0,7,8,9,3] [] Required := by
  refine splitGap ?_ step108848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108849⟩, step108850⟩, True.intro⟩, step108851⟩, True.intro⟩, step108852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25747 : Forces 13 101 9 [1,4,0,0,2,0,6,0,7,8,0,3] [] Required := by
  refine splitGap ?_ step56703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56704⟩, step56705⟩, True.intro⟩, step56706⟩, True.intro⟩, step56707⟩, True.intro⟩, True.intro⟩, step56708⟩, True.intro⟩
  decide +kernel

theorem step56709 : Forces 13 101 10 [1,4,0,0,2,0,6,0,7,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step108853 : Forces 13 101 11 [1,4,9,0,2,0,6,0,7,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step108854 : Forces 13 101 11 [1,4,9,10,2,0,6,0,7,0,8,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step108855 : Forces 13 101 11 [1,4,9,0,2,10,6,0,7,0,8,3] [] Required := by
  refine priced 10000 [(909,p 0xc98a493250710830841478c41852082902),(4546,p 0xa5284210)] ?_
  decide +kernel

theorem step108856 : Forces 13 101 11 [1,4,9,0,2,0,6,10,7,0,8,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c931478a41852082902)] ?_
  decide +kernel

theorem step263552 : Forces 13 101 13 [1,4,9,0,2,0,6,0,7,10,8,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step263553 : Forces 13 101 13 [1,4,9,12,2,0,6,0,7,10,8,3] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step263554 : Forces 13 101 13 [1,4,9,0,2,12,6,0,7,10,8,3] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step263555 : Forces 13 101 13 [1,4,9,0,2,0,6,12,7,10,8,3] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step175493 : Forces 13 101 12 [1,4,9,0,2,0,6,0,7,10,8,3] [] Required := by
  refine splitGap ?_ step263552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263553⟩, True.intro⟩, step263554⟩, True.intro⟩, step263555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108857 : Forces 13 101 11 [1,4,9,0,2,0,6,0,7,10,8,3] [] Required := by
  refine advance 10 12 ?_ step175493
  decide +kernel

theorem step56710 : Forces 13 101 10 [1,4,9,0,2,0,6,0,7,0,8,3] [] Required := by
  refine splitGap ?_ step108853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108854⟩, True.intro⟩, step108855⟩, True.intro⟩, step108856⟩, True.intro⟩, step108857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56711 : Forces 13 101 10 [1,4,0,9,2,0,6,0,7,0,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step56712 : Forces 13 101 10 [1,4,0,0,2,9,6,0,7,0,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step56713 : Forces 13 101 10 [1,4,0,0,2,0,6,9,7,0,8,3] [] Required := by
  refine priced 41 [(1,p 0x19314918a40b51c992628f2c518828c2),(2,p 0x19314916a40a51c992628f2c518828c2),(1,p 0x19314916a40a51c890628d2c518828c2),(1,p 0x5ca52478e628b1c318818c2)] ?_
  decide +kernel

theorem step108858 : Forces 13 101 11 [1,4,0,0,2,0,6,0,7,9,8,3] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step263556 : Forces 13 101 13 [1,4,10,0,2,0,6,0,7,9,8,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step263557 : Forces 13 101 13 [1,4,10,12,2,0,6,0,7,9,8,3] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step263558 : Forces 13 101 13 [1,4,10,0,2,12,6,0,7,9,8,3] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step263559 : Forces 13 101 13 [1,4,10,0,2,0,6,12,7,9,8,3] [] Required := by
  refine priced 4 [(1,p 0xf1cc5162906)] ?_
  decide +kernel

theorem step175494 : Forces 13 101 12 [1,4,10,0,2,0,6,0,7,9,8,3] [] Required := by
  refine splitGap ?_ step263556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263557⟩, True.intro⟩, step263558⟩, True.intro⟩, step263559⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108859 : Forces 13 101 11 [1,4,10,0,2,0,6,0,7,9,8,3] [] Required := by
  refine advance 10 12 ?_ step175494
  decide +kernel

theorem step108860 : Forces 13 101 11 [1,4,0,10,2,0,6,0,7,9,8,3] [] Required := by
  refine priced 10000 [(278,p 0x32520e4c931439882c518828c2),(833,p 0x2a520e44831439882c518828c2),(556,p 0x318c)] ?_
  decide +kernel

theorem step108861 : Forces 13 101 11 [1,4,0,0,2,10,6,0,7,9,8,3] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step108862 : Forces 13 101 11 [1,4,0,0,2,0,6,10,7,9,8,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step56714 : Forces 13 101 10 [1,4,0,0,2,0,6,0,7,9,8,3] [] Required := by
  refine splitGap ?_ step108858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108859⟩, step108860⟩, True.intro⟩, step108861⟩, True.intro⟩, step108862⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25748 : Forces 13 101 9 [1,4,0,0,2,0,6,0,7,0,8,3] [] Required := by
  refine splitGap ?_ step56709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56710⟩, step56711⟩, True.intro⟩, step56712⟩, True.intro⟩, step56713⟩, True.intro⟩, step56714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11678 : Forces 13 101 8 [1,4,0,0,2,0,6,0,7,0,0,3] [] Required := by
  refine splitGap ?_ step25742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25743⟩, step25744⟩, True.intro⟩, step25745⟩, True.intro⟩, step25746⟩, True.intro⟩, step25747⟩, step25748⟩, True.intro⟩
  decide +kernel

theorem step25749 : Forces 13 101 9 [1,4,0,0,2,0,6,0,0,7,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step56715 : Forces 13 101 10 [1,4,8,0,2,0,6,0,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step56716 : Forces 13 101 10 [1,4,8,9,2,0,6,0,0,7,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step56717 : Forces 13 101 10 [1,4,8,0,2,9,6,0,0,7,0,3] [] Required := by
  refine priced 10004 [(417,p 0x3262d4659310716830a41488e41872083902),(83,p 0x3262d4655250710830841478c41862083102),(500,p 0xc98b5154c841c2908),(417,p 0x3262d45484202908)] ?_
  decide +kernel

theorem step56718 : Forces 13 101 10 [1,4,8,0,2,0,6,9,0,7,0,3] [] Required := by
  refine priced 11 [(1,p 0x3262d464a4a0524e44831468a41852082902),(1,p 0x19316a2a4a503c73142908)] ?_
  decide +kernel

theorem step56719 : Forces 13 101 10 [1,4,8,0,2,0,6,0,9,7,0,3] [] Required := by
  refine priced 11 [(1,p 0x3262d431692a520e44831468a41852082902),(1,p 0x19316a26420e3c73142908)] ?_
  decide +kernel

theorem step56720 : Forces 13 101 10 [1,4,8,0,2,0,6,0,0,7,9,3] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step25750 : Forces 13 101 9 [1,4,8,0,2,0,6,0,0,7,0,3] [] Required := by
  refine splitGap ?_ step56715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56716⟩, True.intro⟩, step56717⟩, True.intro⟩, step56718⟩, step56719⟩, True.intro⟩, step56720⟩, True.intro⟩
  decide +kernel

theorem step25751 : Forces 13 101 9 [1,4,0,8,2,0,6,0,0,7,0,3] [] Required := by
  refine priced 10001 [(182,p 0x64c5a8cae520e448314398834518828c2),(727,p 0x64c5a8cae520e44831439882c518828c2),(182,p 0x64c5a8caa4a0e44831439882c518828c2),(545,p 0x18b59321081a318a)] ?_
  decide +kernel

theorem step25752 : Forces 13 101 9 [1,4,0,0,2,8,6,0,0,7,0,3] [] Required := by
  refine priced 4998 [(90,p 0x64c5a8cb2620e31061882933c718838c2),(135,p 0x64c5a8cb25a0e29061482913c718838c2),(158,p 0x19316a2a990838b1c318818c2),(225,p 0x64c5a8a90840b1c318818c2),(158,p 0x64c5a8990840b1c318818c2)] ?_
  decide +kernel

theorem step56721 : Forces 13 101 10 [1,4,0,0,2,0,6,8,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step56722 : Forces 13 101 10 [1,4,9,0,2,0,6,8,0,7,0,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step56723 : Forces 13 101 10 [1,4,0,9,2,0,6,8,0,7,0,3] [] Required := by
  refine priced 28 [(1,p 0x3262d464c4a0524e4c8314418834518828c2),(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step56724 : Forces 13 101 10 [1,4,0,0,2,9,6,8,0,7,0,3] [] Required := by
  refine priced 10004 [(417,p 0x3262d464c4a0624e2d261492913c718838c2),(83,p 0xc98b519292812938f34618830c2),(500,p 0x64c5a8a92940b1c318818c2),(417,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step56725 : Forces 13 101 10 [1,4,0,0,2,0,6,8,9,7,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step108863 : Forces 13 101 11 [1,4,0,0,2,0,6,8,0,7,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step108864 : Forces 13 101 11 [1,4,10,0,2,0,6,8,0,7,9,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step108865 : Forces 13 101 11 [1,4,0,10,2,0,6,8,0,7,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step108866 : Forces 13 101 11 [1,4,0,0,2,10,6,8,0,7,9,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step108867 : Forces 13 101 11 [1,4,0,0,2,0,6,8,10,7,9,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step56726 : Forces 13 101 10 [1,4,0,0,2,0,6,8,0,7,9,3] [] Required := by
  refine splitGap ?_ step108863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108864⟩, step108865⟩, True.intro⟩, step108866⟩, True.intro⟩, True.intro⟩, step108867⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25753 : Forces 13 101 9 [1,4,0,0,2,0,6,8,0,7,0,3] [] Required := by
  refine splitGap ?_ step56721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56722⟩, step56723⟩, True.intro⟩, step56724⟩, True.intro⟩, True.intro⟩, step56725⟩, True.intro⟩, step56726⟩, True.intro⟩
  decide +kernel

theorem step56727 : Forces 13 101 10 [1,4,0,0,2,0,6,0,8,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step56728 : Forces 13 101 10 [1,4,9,0,2,0,6,0,8,7,0,3] [] Required := by
  refine priced 11 [(1,p 0x3262d431692a520e44831468a41852082902),(1,p 0x3262d42d6926420e3c73142908)] ?_
  decide +kernel

theorem step56729 : Forces 13 101 10 [1,4,0,9,2,0,6,0,8,7,0,3] [] Required := by
  refine priced 9999 [(81,p 0x3262d4316932620e54a31449883c718838c2),(569,p 0x3262d43169324a0e4c831439882c518828c2),(407,p 0x3262d431692a4a0e44831439882c518828c2)] ?_
  decide +kernel

theorem step56730 : Forces 13 101 10 [1,4,0,0,2,9,6,0,8,7,0,3] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step56731 : Forces 13 101 10 [1,4,0,0,2,0,6,9,8,7,0,3] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step108868 : Forces 13 101 11 [1,4,0,0,2,0,6,0,8,7,9,3] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step108869 : Forces 13 101 11 [1,4,10,0,2,0,6,0,8,7,9,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step108870 : Forces 13 101 11 [1,4,0,10,2,0,6,0,8,7,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step108871 : Forces 13 101 11 [1,4,0,0,2,10,6,0,8,7,9,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step108872 : Forces 13 101 11 [1,4,0,0,2,0,6,10,8,7,9,3] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step56732 : Forces 13 101 10 [1,4,0,0,2,0,6,0,8,7,9,3] [] Required := by
  refine splitGap ?_ step108868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108869⟩, step108870⟩, True.intro⟩, step108871⟩, True.intro⟩, step108872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25754 : Forces 13 101 9 [1,4,0,0,2,0,6,0,8,7,0,3] [] Required := by
  refine splitGap ?_ step56727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56728⟩, step56729⟩, True.intro⟩, step56730⟩, True.intro⟩, step56731⟩, True.intro⟩, True.intro⟩, step56732⟩, True.intro⟩
  decide +kernel

theorem step56733 : Forces 13 101 10 [1,4,0,0,2,0,6,0,0,7,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step108873 : Forces 13 101 11 [1,4,9,0,2,0,6,0,0,7,8,3] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step108874 : Forces 13 101 11 [1,4,9,10,2,0,6,0,0,7,8,3] [] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c83143988),(1,p 0xca64a0e4473143188),(1,p 0x4d321071e318a)] ?_
  decide +kernel

theorem step108875 : Forces 13 101 11 [1,4,9,0,2,10,6,0,0,7,8,3] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step263560 : Forces 13 101 13 [1,4,9,0,2,0,6,10,0,7,8,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step263561 : Forces 13 101 13 [1,4,9,12,2,0,6,10,0,7,8,3] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step263562 : Forces 13 101 13 [1,4,9,0,2,12,6,10,0,7,8,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step263563 : Forces 13 101 13 [1,4,9,0,2,0,6,10,12,7,8,3] [] Required := by
  refine priced 2 [(1,p 0x3463142908)] ?_
  decide +kernel

theorem step175495 : Forces 13 101 12 [1,4,9,0,2,0,6,10,0,7,8,3] [] Required := by
  refine splitGap ?_ step263560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263561⟩, True.intro⟩, step263562⟩, True.intro⟩, True.intro⟩, step263563⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108876 : Forces 13 101 11 [1,4,9,0,2,0,6,10,0,7,8,3] [] Required := by
  refine advance 10 12 ?_ step175495
  decide +kernel

theorem step108877 : Forces 13 101 11 [1,4,9,0,2,0,6,0,10,7,8,3] [] Required := by
  refine priced 10003 [(435,p 0x2e520e44831468a41852082902),(435,p 0x2a4a0e3c731458a41852082902),(1304,p 0x26420e3c73142908)] ?_
  decide +kernel

theorem step56734 : Forces 13 101 10 [1,4,9,0,2,0,6,0,0,7,8,3] [] Required := by
  refine splitGap ?_ step108873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108874⟩, True.intro⟩, step108875⟩, True.intro⟩, step108876⟩, step108877⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56735 : Forces 13 101 10 [1,4,0,9,2,0,6,0,0,7,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step56736 : Forces 13 101 10 [1,4,0,0,2,9,6,0,0,7,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step56737 : Forces 13 101 10 [1,4,0,0,2,0,6,9,0,7,8,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step108878 : Forces 13 101 11 [1,4,0,0,2,0,6,0,9,7,8,3] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step108879 : Forces 13 101 11 [1,4,10,0,2,0,6,0,9,7,8,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step108880 : Forces 13 101 11 [1,4,0,10,2,0,6,0,9,7,8,3] [] Required := by
  refine priced 9 [(1,p 0x2e520e44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step108881 : Forces 13 101 11 [1,4,0,0,2,10,6,0,9,7,8,3] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step108882 : Forces 13 101 11 [1,4,0,0,2,0,6,10,9,7,8,3] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step56738 : Forces 13 101 10 [1,4,0,0,2,0,6,0,9,7,8,3] [] Required := by
  refine splitGap ?_ step108878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108879⟩, step108880⟩, True.intro⟩, step108881⟩, True.intro⟩, step108882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25755 : Forces 13 101 9 [1,4,0,0,2,0,6,0,0,7,8,3] [] Required := by
  refine splitGap ?_ step56733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56734⟩, step56735⟩, True.intro⟩, step56736⟩, True.intro⟩, step56737⟩, step56738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11679 : Forces 13 101 8 [1,4,0,0,2,0,6,0,0,7,0,3] [] Required := by
  refine splitGap ?_ step25749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25750⟩, step25751⟩, True.intro⟩, step25752⟩, True.intro⟩, step25753⟩, step25754⟩, True.intro⟩, step25755⟩, True.intro⟩
  decide +kernel

end Pure13L101
