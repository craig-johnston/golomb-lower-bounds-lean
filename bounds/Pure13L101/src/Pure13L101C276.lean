import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11689 : Forces 13 101 8 [1,4,0,0,2,0,0,0,6,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca6990628f2c518828c2),(1,p 0x1964c5249a688e628d24418820c2),(1,p 0x64c5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step25798 : Forces 13 101 9 [1,4,7,0,2,0,0,0,6,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb262926534c831478a41852082902),(1,p 0xcb262924d344731468841842082102),(1,p 0x3262944d13c63142908)] ?_
  decide +kernel

theorem step25799 : Forces 13 101 9 [1,4,7,8,2,0,0,0,6,0,0,3] [] Required := by
  refine priced 18 [(1,p 0xcb262926534c83143988),(1,p 0xcb262924d34473143188),(1,p 0x19314a2689e318a)] ?_
  decide +kernel

theorem step25800 : Forces 13 101 9 [1,4,7,0,2,8,0,0,6,0,0,3] [] Required := by
  refine priced 10000 [(556,p 0x659314932a92730939478c41862083102),(277,p 0x65931492a990730839468c41852082902),(556,p 0x65529492239ce),(833,p 0x19294a2239ce),(556,p 0x64a52839ce)] ?_
  decide +kernel

theorem step56824 : Forces 13 101 10 [1,4,7,0,2,0,8,0,6,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step56825 : Forces 13 101 10 [1,4,7,9,2,0,8,0,6,0,0,3] [] Required := by
  refine collision 1 3 3 5 11 ?_
  decide +kernel

theorem step56826 : Forces 13 101 10 [1,4,7,0,2,9,8,0,6,0,0,3] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step56827 : Forces 13 101 10 [1,4,7,0,2,0,8,9,6,0,0,3] [] Required := by
  refine priced 11 [(1,p 0x32c98a48c5205a8e4c931478c41852082902)] ?_
  decide +kernel

theorem step56828 : Forces 13 101 10 [1,4,7,0,2,0,8,0,6,9,0,3] [] Required := by
  refine priced 10000 [(806,p 0x3262d431692a520e44831468a41852082902),(162,p 0x3262d431692a4a0e3c731468a41852082902),(322,p 0xc98b50c5a4a92838f1cc5162906),(1129,p 0x62d621081a318a)] ?_
  decide +kernel

theorem step56829 : Forces 13 101 10 [1,4,7,0,2,0,8,0,6,0,9,3] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step25801 : Forces 13 101 9 [1,4,7,0,2,0,8,0,6,0,0,3] [] Required := by
  refine splitGap ?_ step56824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56825⟩, True.intro⟩, step56826⟩, True.intro⟩, step56827⟩, True.intro⟩, step56828⟩, step56829⟩, True.intro⟩
  decide +kernel

theorem step25802 : Forces 13 101 9 [1,4,7,0,2,0,0,8,6,0,0,3] [] Required := by
  refine priced 10 [(1,p 0x659314918a4154c931468c41852082902)] ?_
  decide +kernel

theorem step25803 : Forces 13 101 9 [1,4,7,0,2,0,0,0,6,8,0,3] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d255544831468a41852082902),(1,p 0x316b2279a318a)] ?_
  decide +kernel

theorem step25804 : Forces 13 101 9 [1,4,7,0,2,0,0,0,6,0,8,3] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step11690 : Forces 13 101 8 [1,4,7,0,2,0,0,0,6,0,0,3] [] Required := by
  refine splitGap ?_ step25798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25799⟩, True.intro⟩, step25800⟩, step25801⟩, step25802⟩, True.intro⟩, step25803⟩, step25804⟩, True.intro⟩
  decide +kernel

theorem step11691 : Forces 13 101 8 [1,4,0,7,2,0,0,0,6,0,0,3] [] Required := by
  refine priced 10003 [(133,p 0xcb262926554c9314418834618830c2),(534,p 0xcb262926554c831439882c518828c2),(400,p 0xcb2629255344731439882c518828c2),(266,p 0x19294a1e318c),(267,p 0x5ca528318c)] ?_
  decide +kernel

theorem step25805 : Forces 13 101 9 [1,4,0,0,2,7,0,0,6,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f2c518828c2),(1,p 0xcb262924d320e60e728d24418820c2),(1,p 0x19314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step25806 : Forces 13 101 9 [1,4,8,0,2,7,0,0,6,0,0,3] [] Required := by
  refine priced 10000 [(556,p 0x659314932a92730939478c41862083102),(277,p 0x65931492a990730839468c41852082902),(556,p 0x65529492239ce),(833,p 0x19294a2239ce),(556,p 0x64a52839ce)] ?_
  decide +kernel

theorem step25807 : Forces 13 101 9 [1,4,0,8,2,7,0,0,6,0,0,3] [] Required := by
  refine priced 10001 [(455,p 0x659314932a92730839441c83c618830c2),(454,p 0x659314932992730839439c82c518828c2),(455,p 0x64a52839ce)] ?_
  decide +kernel

theorem step25808 : Forces 13 101 9 [1,4,0,0,2,7,8,0,6,0,0,3] [] Required := by
  refine priced 9999 [(345,p 0x659314932620e29061482913c718838c2),(172,p 0x659314932520e250612828f3c618830c2),(604,p 0x1964a524990838b1c318818c2),(258,p 0x659294910840b1c318818c2)] ?_
  decide +kernel

theorem step25809 : Forces 13 101 9 [1,4,0,0,2,7,0,8,6,0,0,3] [] Required := by
  refine priced 10000 [(321,p 0x659314918a41928e614728f34618830c2),(448,p 0x659314918a41524e612728f34618830c2),(257,p 0x195ca52439ce1c318818c2)] ?_
  decide +kernel

theorem step25810 : Forces 13 101 9 [1,4,0,0,2,7,0,0,6,8,0,3] [] Required := by
  refine priced 10003 [(667,p 0x64c5a862d265528e612728f34618830c2),(666,p 0x64c5a85ad24cf1ce60e728b1c318818c2),(1334,p 0x5ad6)] ?_
  decide +kernel

theorem step108922 : Forces 13 101 11 [1,4,0,0,2,7,0,0,6,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step108923 : Forces 13 101 11 [1,4,10,0,2,7,0,0,6,0,8,3] [] Required := by
  refine priced 9998 [(769,p 0x19314932a92730939478c41862083102),(769,p 0x294a2239ce),(1539,p 0x5294)] ?_
  decide +kernel

theorem step108924 : Forces 13 101 11 [1,4,0,10,2,7,0,0,6,0,8,3] [] Required := by
  refine priced 9997 [(476,p 0x19314932992730839439c834618830c2),(476,p 0x1931492a990730739439c82c518828c2),(2381,p 0x294a2239ce)] ?_
  decide +kernel

theorem step263624 : Forces 13 101 13 [1,4,0,0,2,7,10,0,6,0,8,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step263625 : Forces 13 101 13 [1,4,12,0,2,7,10,0,6,0,8,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step263626 : Forces 13 101 13 [1,4,0,12,2,7,10,0,6,0,8,3] [] Required := by
  refine priced 9995 [(333,p 0xc98a499310714830a4144a083c718838c2),(500,p 0x64c524a928389418420a34518828c2)] ?_
  decide +kernel

theorem step263627 : Forces 13 101 13 [1,4,0,0,2,7,10,12,6,0,8,3] [] Required := by
  refine priced 11 [(1,p 0x326292314814a38f34518828c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step353793 : Forces 13 101 14 [1,4,0,0,2,7,10,0,6,12,8,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step353794 : Forces 13 101 14 [1,4,13,0,2,7,10,0,6,12,8,3] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step353795 : Forces 13 101 14 [1,4,0,13,2,7,10,0,6,12,8,3] [] Required := by
  refine priced 10002 [(645,p 0xc9483894184a0a34618828c2),(323,p 0xa928388418420a2c518828c2)] ?_
  decide +kernel

theorem step353796 : Forces 13 101 14 [1,4,0,0,2,7,10,13,6,12,8,3] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step263628 : Forces 13 101 13 [1,4,0,0,2,7,10,0,6,12,8,3] [] Required := by
  refine splitGap ?_ step353793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353794⟩, step353795⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175559 : Forces 13 101 12 [1,4,0,0,2,7,10,0,6,0,8,3] [] Required := by
  refine splitGap ?_ step263624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263625⟩, step263626⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263627⟩, True.intro⟩, step263628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108925 : Forces 13 101 11 [1,4,0,0,2,7,10,0,6,0,8,3] [] Required := by
  refine advance 10 12 ?_ step175559
  decide +kernel

theorem step108926 : Forces 13 101 11 [1,4,0,0,2,7,0,10,6,0,8,3] [] Required := by
  refine priced 9998 [(417,p 0x19314918a41524e612728f34618830c2),(416,p 0x19314918a41524e612728f34518828c2),(834,p 0x14a50739c18c6),(833,p 0x5294)] ?_
  decide +kernel

theorem step108927 : Forces 13 101 11 [1,4,0,0,2,7,0,0,6,10,8,3] [] Required := by
  refine priced 10005 [(556,p 0x65524e612728f34618830c2),(555,p 0x5511ce60e728d1c318818c2),(556,p 0x4cf1ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step56830 : Forces 13 101 10 [1,4,0,0,2,7,0,0,6,0,8,3] [] Required := by
  refine splitGap ?_ step108922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108923⟩, step108924⟩, True.intro⟩, True.intro⟩, step108925⟩, step108926⟩, True.intro⟩, step108927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25811 : Forces 13 101 9 [1,4,0,0,2,7,0,0,6,0,8,3] [] Required := by
  refine advance 4 6 ?_ step56830
  decide +kernel

theorem step11692 : Forces 13 101 8 [1,4,0,0,2,7,0,0,6,0,0,3] [] Required := by
  refine splitGap ?_ step25805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25806⟩, step25807⟩, True.intro⟩, True.intro⟩, step25808⟩, step25809⟩, True.intro⟩, step25810⟩, step25811⟩, True.intro⟩
  decide +kernel

theorem step25812 : Forces 13 101 9 [1,4,0,0,2,0,7,0,6,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step56831 : Forces 13 101 10 [1,4,8,0,2,0,7,0,6,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step56832 : Forces 13 101 10 [1,4,8,9,2,0,7,0,6,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step56833 : Forces 13 101 10 [1,4,8,0,2,9,7,0,6,0,0,3] [] Required := by
  refine priced 9999 [(714,p 0x32c98a497290712830941478e41862083102),(715,p 0x655294926420e),(1071,p 0xcaa5292)] ?_
  decide +kernel

theorem step56834 : Forces 13 101 10 [1,4,8,0,2,0,7,9,6,0,0,3] [] Required := by
  refine priced 11 [(1,p 0x32c98a48c5205a8e4c931478c41852082902)] ?_
  decide +kernel

theorem step108928 : Forces 13 101 11 [1,4,8,0,2,0,7,0,6,9,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step108929 : Forces 13 101 11 [1,4,8,10,2,0,7,0,6,9,0,3] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step108930 : Forces 13 101 11 [1,4,8,0,2,10,7,0,6,9,0,3] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step108931 : Forces 13 101 11 [1,4,8,0,2,0,7,10,6,9,0,3] [] Required := by
  refine priced 10002 [(75,p 0xc98b50c5a462d04c831478c41852082902),(373,p 0xc98b50c5a462d04c831478a41852082902),(74,p 0xc98b50c5a462d044831478a41852082902),(299,p 0xc98b50c5a462d044831468a41852082902),(75,p 0x3262d4316922418a34520c2904),(149,p 0x3262d43c73143108),(373,p 0x3262d43c73142908),(149,p 0x3262d43c63142908),(75,p 0x3262d4)] ?_
  decide +kernel

theorem step108932 : Forces 13 101 11 [1,4,8,0,2,0,7,0,6,9,10,3] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step56835 : Forces 13 101 10 [1,4,8,0,2,0,7,0,6,9,0,3] [] Required := by
  refine splitGap ?_ step108928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108929⟩, True.intro⟩, step108930⟩, True.intro⟩, step108931⟩, True.intro⟩, True.intro⟩, step108932⟩, True.intro⟩
  decide +kernel

theorem step56836 : Forces 13 101 10 [1,4,8,0,2,0,7,0,6,0,9,3] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step25813 : Forces 13 101 9 [1,4,8,0,2,0,7,0,6,0,0,3] [] Required := by
  refine splitGap ?_ step56831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56832⟩, True.intro⟩, step56833⟩, True.intro⟩, step56834⟩, True.intro⟩, step56835⟩, step56836⟩, True.intro⟩
  decide +kernel

theorem step25814 : Forces 13 101 9 [1,4,0,8,2,0,7,0,6,0,0,3] [] Required := by
  refine priced 10002 [(128,p 0x659314932620e54a31449883c718838c2),(257,p 0x659314932520e4c831439882c518828c2),(384,p 0x65931492a520e44831439882c518828c2),(257,p 0x65931492a4a0e44831439882c518828c2),(769,p 0x2e5294)] ?_
  decide +kernel

theorem step25815 : Forces 13 101 9 [1,4,0,0,2,8,7,0,6,0,0,3] [] Required := by
  refine priced 9999 [(345,p 0x659314932620e29061482913c718838c2),(172,p 0x659314932520e250612828f3c618830c2),(604,p 0x1964a524990838b1c318818c2),(258,p 0x659294910840b1c318818c2)] ?_
  decide +kernel

theorem step25816 : Forces 13 101 9 [1,4,0,0,2,0,7,8,6,0,0,3] [] Required := by
  refine priced 9998 [(85,p 0x659314918a40c51ca94628f34518828c2),(84,p 0x659314918a40b51c992628f34518828c2),(678,p 0x659314918a40a51c992628f34518828c2),(85,p 0x659314918a40a51c890628b2c518828c2),(254,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step56837 : Forces 13 101 10 [1,4,0,0,2,0,7,0,6,8,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step56838 : Forces 13 101 10 [1,4,9,0,2,0,7,0,6,8,0,3] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step56839 : Forces 13 101 10 [1,4,0,9,2,0,7,0,6,8,0,3] [] Required := by
  refine priced 9999 [(81,p 0x3262d4316932620e54a31449883c718838c2),(569,p 0x3262d43169324a0e4c831439882c518828c2),(407,p 0x3262d431692a4a0e44831439882c518828c2)] ?_
  decide +kernel

theorem step56840 : Forces 13 101 10 [1,4,0,0,2,9,7,0,6,8,0,3] [] Required := by
  refine priced 9999 [(286,p 0x3262d4316932520e250612828f3c618830c2),(285,p 0x3262d431692e520e250612828f34518828c2),(572,p 0xc98b50c5a4990838d1c318818c2),(571,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step56841 : Forces 13 101 10 [1,4,0,0,2,0,7,9,6,8,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step108933 : Forces 13 101 11 [1,4,0,0,2,0,7,0,6,8,9,3] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step108934 : Forces 13 101 11 [1,4,10,0,2,0,7,0,6,8,9,3] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step108935 : Forces 13 101 11 [1,4,0,10,2,0,7,0,6,8,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step108936 : Forces 13 101 11 [1,4,0,0,2,10,7,0,6,8,9,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step108937 : Forces 13 101 11 [1,4,0,0,2,0,7,10,6,8,9,3] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step56842 : Forces 13 101 10 [1,4,0,0,2,0,7,0,6,8,9,3] [] Required := by
  refine splitGap ?_ step108933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108934⟩, step108935⟩, True.intro⟩, step108936⟩, True.intro⟩, step108937⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25817 : Forces 13 101 9 [1,4,0,0,2,0,7,0,6,8,0,3] [] Required := by
  refine splitGap ?_ step56837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56838⟩, step56839⟩, True.intro⟩, step56840⟩, True.intro⟩, step56841⟩, True.intro⟩, True.intro⟩, step56842⟩, True.intro⟩
  decide +kernel

theorem step56843 : Forces 13 101 10 [1,4,0,0,2,0,7,0,6,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step108938 : Forces 13 101 11 [1,4,9,0,2,0,7,0,6,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step108939 : Forces 13 101 11 [1,4,9,10,2,0,7,0,6,0,8,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step433088 : Forces 13 101 16 [1,4,9,0,2,10,7,0,6,0,8,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step433089 : Forces 13 101 16 [1,4,9,15,2,10,7,0,6,0,8,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step433090 : Forces 13 101 16 [1,4,9,0,2,10,7,15,6,0,8,3] [] Required := by
  refine priced 11 [(1,p 0xc98a48a52078c41852082902)] ?_
  decide +kernel

theorem step444845 : Forces 13 101 17 [1,4,9,0,2,10,7,0,6,15,8,3] [16] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step444846 : Forces 13 101 17 [1,4,9,16,2,10,7,0,6,15,8,3] [] Required := by
  refine collision 0 5 8 12 32 ?_
  decide +kernel

theorem step444847 : Forces 13 101 17 [1,4,9,0,2,10,7,16,6,15,8,3] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step433091 : Forces 13 101 16 [1,4,9,0,2,10,7,0,6,15,8,3] [] Required := by
  refine splitGap ?_ step444845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444846⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406247 : Forces 13 101 15 [1,4,9,0,2,10,7,0,6,0,8,3] [] Required := by
  refine splitGap ?_ step433088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433089⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433090⟩, True.intro⟩, step433091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353797 : Forces 13 101 14 [1,4,9,0,2,10,7,0,6,0,8,3] [] Required := by
  refine advance 0 3 ?_ step406247
  decide +kernel

theorem step263629 : Forces 13 101 13 [1,4,9,0,2,10,7,0,6,0,8,3] [] Required := by
  refine advance 1 3 ?_ step353797
  decide +kernel

theorem step175560 : Forces 13 101 12 [1,4,9,0,2,10,7,0,6,0,8,3] [] Required := by
  refine advance 4 6 ?_ step263629
  decide +kernel

theorem step108940 : Forces 13 101 11 [1,4,9,0,2,10,7,0,6,0,8,3] [] Required := by
  refine advance 10 12 ?_ step175560
  decide +kernel

theorem step108941 : Forces 13 101 11 [1,4,9,0,2,0,7,10,6,0,8,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c931478a41852082902)] ?_
  decide +kernel

theorem step263630 : Forces 13 101 13 [1,4,9,0,2,0,7,0,6,10,8,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step263631 : Forces 13 101 13 [1,4,9,12,2,0,7,0,6,10,8,3] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step263632 : Forces 13 101 13 [1,4,9,0,2,12,7,0,6,10,8,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step263633 : Forces 13 101 13 [1,4,9,0,2,0,7,12,6,10,8,3] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step175561 : Forces 13 101 12 [1,4,9,0,2,0,7,0,6,10,8,3] [] Required := by
  refine splitGap ?_ step263630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263631⟩, True.intro⟩, step263632⟩, True.intro⟩, step263633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108942 : Forces 13 101 11 [1,4,9,0,2,0,7,0,6,10,8,3] [] Required := by
  refine advance 10 12 ?_ step175561
  decide +kernel

theorem step56844 : Forces 13 101 10 [1,4,9,0,2,0,7,0,6,0,8,3] [] Required := by
  refine splitGap ?_ step108938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108939⟩, True.intro⟩, step108940⟩, True.intro⟩, step108941⟩, True.intro⟩, step108942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56845 : Forces 13 101 10 [1,4,0,9,2,0,7,0,6,0,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step56846 : Forces 13 101 10 [1,4,0,0,2,9,7,0,6,0,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step56847 : Forces 13 101 10 [1,4,0,0,2,0,7,9,6,0,8,3] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step108943 : Forces 13 101 11 [1,4,0,0,2,0,7,0,6,9,8,3] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step108944 : Forces 13 101 11 [1,4,10,0,2,0,7,0,6,9,8,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step108945 : Forces 13 101 11 [1,4,0,10,2,0,7,0,6,9,8,3] [] Required := by
  refine priced 9 [(1,p 0x2e520e44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step108946 : Forces 13 101 11 [1,4,0,0,2,10,7,0,6,9,8,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step108947 : Forces 13 101 11 [1,4,0,0,2,0,7,10,6,9,8,3] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step56848 : Forces 13 101 10 [1,4,0,0,2,0,7,0,6,9,8,3] [] Required := by
  refine splitGap ?_ step108943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108944⟩, step108945⟩, True.intro⟩, step108946⟩, True.intro⟩, step108947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25818 : Forces 13 101 9 [1,4,0,0,2,0,7,0,6,0,8,3] [] Required := by
  refine splitGap ?_ step56843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56844⟩, step56845⟩, True.intro⟩, step56846⟩, True.intro⟩, step56847⟩, True.intro⟩, step56848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11693 : Forces 13 101 8 [1,4,0,0,2,0,7,0,6,0,0,3] [] Required := by
  refine splitGap ?_ step25812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25813⟩, step25814⟩, True.intro⟩, step25815⟩, True.intro⟩, step25816⟩, True.intro⟩, step25817⟩, step25818⟩, True.intro⟩
  decide +kernel

theorem step11694 : Forces 13 101 8 [1,4,0,0,2,0,0,7,6,0,0,3] [] Required := by
  refine priced 10002 [(236,p 0xcb2629231482ea92628f34618830c2),(40,p 0xcb2629231482ea92628d34618828c2),(236,p 0xcb2629231482a992628d34618828c2),(433,p 0xcb2629231482a990628d2c518828c2),(79,p 0xc5ac89a318a1c318818c2)] ?_
  decide +kernel

theorem step25819 : Forces 13 101 9 [1,4,0,0,2,0,0,0,6,7,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca6990628f2c518828c2),(1,p 0xc98b50c5a49a688e628d24418820c2),(1,p 0x64c5a89a278c628b1c318818c2)] ?_
  decide +kernel

theorem step25820 : Forces 13 101 9 [1,4,8,0,2,0,0,0,6,7,0,3] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step25821 : Forces 13 101 9 [1,4,0,8,2,0,0,0,6,7,0,3] [] Required := by
  refine priced 10000 [(889,p 0x64c5a862d26534c831439882c518828c2),(222,p 0x64c5a862d25533c731439882c518828c2),(333,p 0xc5ac79a318a)] ?_
  decide +kernel

theorem step25822 : Forces 13 101 9 [1,4,0,0,2,8,0,0,6,7,0,3] [] Required := by
  refine priced 10003 [(667,p 0x64c5a862d265528e612728f34618830c2),(666,p 0x64c5a85ad24cf1ce60e728b1c318818c2),(1334,p 0x5ad6)] ?_
  decide +kernel

theorem step56849 : Forces 13 101 10 [1,4,0,0,2,0,8,0,6,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step56850 : Forces 13 101 10 [1,4,9,0,2,0,8,0,6,7,0,3] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step56851 : Forces 13 101 10 [1,4,0,9,2,0,8,0,6,7,0,3] [] Required := by
  refine priced 9999 [(81,p 0x3262d4316932620e54a31449883c718838c2),(569,p 0x3262d43169324a0e4c831439882c518828c2),(407,p 0x3262d431692a4a0e44831439882c518828c2)] ?_
  decide +kernel

theorem step56852 : Forces 13 101 10 [1,4,0,0,2,9,8,0,6,7,0,3] [] Required := by
  refine priced 9999 [(286,p 0x3262d4316932520e250612828f3c618830c2),(285,p 0x3262d431692e520e250612828f34518828c2),(572,p 0xc98b50c5a4990838d1c318818c2),(571,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step56853 : Forces 13 101 10 [1,4,0,0,2,0,8,9,6,7,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step56854 : Forces 13 101 10 [1,4,0,0,2,0,8,0,6,7,9,3] [] Required := by
  refine priced 10000 [(833,p 0x5ca41c890628f2c518828c2),(834,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step25823 : Forces 13 101 9 [1,4,0,0,2,0,8,0,6,7,0,3] [] Required := by
  refine splitGap ?_ step56849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56850⟩, step56851⟩, True.intro⟩, step56852⟩, True.intro⟩, step56853⟩, True.intro⟩, True.intro⟩, step56854⟩, True.intro⟩
  decide +kernel

theorem step25824 : Forces 13 101 9 [1,4,0,0,2,0,0,8,6,7,0,3] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d231682a990628d2c518828c2)] ?_
  decide +kernel

theorem step25825 : Forces 13 101 9 [1,4,0,0,2,0,0,0,6,7,8,3] [] Required := by
  refine priced 10003 [(541,p 0xcaa890628f2c518828c2),(540,p 0xaa278e628d2c318818c2),(270,p 0x9a278e628d1c318818c2),(541,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step11695 : Forces 13 101 8 [1,4,0,0,2,0,0,0,6,7,0,3] [] Required := by
  refine splitGap ?_ step25819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25820⟩, step25821⟩, True.intro⟩, step25822⟩, step25823⟩, step25824⟩, True.intro⟩, True.intro⟩, step25825⟩, True.intro⟩
  decide +kernel

theorem step25826 : Forces 13 101 9 [1,4,0,0,2,0,0,0,6,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step56855 : Forces 13 101 10 [1,4,8,0,2,0,0,0,6,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step56856 : Forces 13 101 10 [1,4,8,9,2,0,0,0,6,0,7,3] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step56857 : Forces 13 101 10 [1,4,8,0,2,9,0,0,6,0,7,3] [] Required := by
  refine priced 9998 [(769,p 0x1931492e990730839478c41862083102),(3846,p 0x294a2239ce)] ?_
  decide +kernel

theorem step175562 : Forces 13 101 12 [1,4,8,0,2,0,9,0,6,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step175563 : Forces 13 101 12 [1,4,8,11,2,0,9,0,6,0,7,3] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step175564 : Forces 13 101 12 [1,4,8,0,2,11,9,0,6,0,7,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step406248 : Forces 13 101 15 [1,4,8,0,2,0,9,11,6,0,7,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step406249 : Forces 13 101 15 [1,4,8,14,2,0,9,11,6,0,7,3] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step433092 : Forces 13 101 16 [1,4,8,0,2,14,9,11,6,0,7,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step433093 : Forces 13 101 16 [1,4,8,15,2,14,9,11,6,0,7,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step433094 : Forces 13 101 16 [1,4,8,0,2,14,9,11,6,15,7,3] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step406250 : Forces 13 101 15 [1,4,8,0,2,14,9,11,6,0,7,3] [] Required := by
  refine splitGap ?_ step433092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433093⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406251 : Forces 13 101 15 [1,4,8,0,2,0,9,11,6,14,7,3] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step353798 : Forces 13 101 14 [1,4,8,0,2,0,9,11,6,0,7,3] [] Required := by
  refine splitGap ?_ step406248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406249⟩, True.intro⟩, step406250⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263634 : Forces 13 101 13 [1,4,8,0,2,0,9,11,6,0,7,3] [] Required := by
  refine advance 0 3 ?_ step353798
  decide +kernel

theorem step175565 : Forces 13 101 12 [1,4,8,0,2,0,9,11,6,0,7,3] [] Required := by
  refine advance 1 3 ?_ step263634
  decide +kernel

theorem step406252 : Forces 13 101 15 [1,4,8,0,2,0,9,0,6,11,7,3] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step406253 : Forces 13 101 15 [1,4,8,14,2,0,9,0,6,11,7,3] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step433095 : Forces 13 101 16 [1,4,8,0,2,14,9,0,6,11,7,3] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step433096 : Forces 13 101 16 [1,4,8,15,2,14,9,0,6,11,7,3] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step433097 : Forces 13 101 16 [1,4,8,0,2,14,9,15,6,11,7,3] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step406254 : Forces 13 101 15 [1,4,8,0,2,14,9,0,6,11,7,3] [] Required := by
  refine splitGap ?_ step433095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433096⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step433098 : Forces 13 101 16 [1,4,8,0,2,0,9,14,6,11,7,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step433099 : Forces 13 101 16 [1,4,8,15,2,0,9,14,6,11,7,3] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step433100 : Forces 13 101 16 [1,4,8,0,2,15,9,14,6,11,7,3] [] Required := by
  refine collision 5 7 8 11 24 ?_
  decide +kernel

theorem step406255 : Forces 13 101 15 [1,4,8,0,2,0,9,14,6,11,7,3] [] Required := by
  refine splitGap ?_ step433098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433099⟩, True.intro⟩, step433100⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353799 : Forces 13 101 14 [1,4,8,0,2,0,9,0,6,11,7,3] [] Required := by
  refine splitGap ?_ step406252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406253⟩, True.intro⟩, step406254⟩, True.intro⟩, step406255⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263635 : Forces 13 101 13 [1,4,8,0,2,0,9,0,6,11,7,3] [] Required := by
  refine advance 0 3 ?_ step353799
  decide +kernel

theorem step175566 : Forces 13 101 12 [1,4,8,0,2,0,9,0,6,11,7,3] [] Required := by
  refine advance 1 3 ?_ step263635
  decide +kernel

theorem step108948 : Forces 13 101 11 [1,4,8,0,2,0,9,0,6,0,7,3] [] Required := by
  refine splitGap ?_ step175562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175563⟩, True.intro⟩, step175564⟩, True.intro⟩, step175565⟩, True.intro⟩, step175566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56858 : Forces 13 101 10 [1,4,8,0,2,0,9,0,6,0,7,3] [] Required := by
  refine advance 10 12 ?_ step108948
  decide +kernel

theorem step175567 : Forces 13 101 12 [1,4,8,0,2,0,0,9,6,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step175568 : Forces 13 101 12 [1,4,8,11,2,0,0,9,6,0,7,3] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step175569 : Forces 13 101 12 [1,4,8,0,2,11,0,9,6,0,7,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step406256 : Forces 13 101 15 [1,4,8,0,2,0,11,9,6,0,7,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step406257 : Forces 13 101 15 [1,4,8,14,2,0,11,9,6,0,7,3] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step449333 : Forces 13 101 18 [1,4,8,0,2,14,11,9,6,0,7,3] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449334 : Forces 13 101 18 [1,4,8,17,2,14,11,9,6,0,7,3] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step449335 : Forces 13 101 18 [1,4,8,0,2,14,11,9,6,17,7,3] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step444848 : Forces 13 101 17 [1,4,8,0,2,14,11,9,6,0,7,3] [] Required := by
  refine splitGap ?_ step449333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step433101 : Forces 13 101 16 [1,4,8,0,2,14,11,9,6,0,7,3] [] Required := by
  refine advance 4 6 ?_ step444848
  decide +kernel

theorem step406258 : Forces 13 101 15 [1,4,8,0,2,14,11,9,6,0,7,3] [] Required := by
  refine advance 7 9 ?_ step433101
  decide +kernel

theorem step406259 : Forces 13 101 15 [1,4,8,0,2,0,11,9,6,14,7,3] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step353800 : Forces 13 101 14 [1,4,8,0,2,0,11,9,6,0,7,3] [] Required := by
  refine splitGap ?_ step406256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406257⟩, True.intro⟩, step406258⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263636 : Forces 13 101 13 [1,4,8,0,2,0,11,9,6,0,7,3] [] Required := by
  refine advance 0 3 ?_ step353800
  decide +kernel

theorem step175570 : Forces 13 101 12 [1,4,8,0,2,0,11,9,6,0,7,3] [] Required := by
  refine advance 1 3 ?_ step263636
  decide +kernel

theorem step175571 : Forces 13 101 12 [1,4,8,0,2,0,0,9,6,11,7,3] [] Required := by
  refine priced 2 [(1,p 0xf3463142908)] ?_
  decide +kernel

theorem step108949 : Forces 13 101 11 [1,4,8,0,2,0,0,9,6,0,7,3] [] Required := by
  refine splitGap ?_ step175567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175568⟩, True.intro⟩, step175569⟩, step175570⟩, True.intro⟩, True.intro⟩, step175571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56859 : Forces 13 101 10 [1,4,8,0,2,0,0,9,6,0,7,3] [] Required := by
  refine advance 10 12 ?_ step108949
  decide +kernel

theorem step56860 : Forces 13 101 10 [1,4,8,0,2,0,0,0,6,9,7,3] [] Required := by
  refine priced 33 [(1,p 0x6533c731468a41852082902),(8,p 0x4d13c63142908),(2,p 0x44f3463142908),(2,p 0x739c2908)] ?_
  decide +kernel

theorem step25827 : Forces 13 101 9 [1,4,8,0,2,0,0,0,6,0,7,3] [] Required := by
  refine splitGap ?_ step56855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56856⟩, True.intro⟩, step56857⟩, step56858⟩, step56859⟩, True.intro⟩, step56860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25828 : Forces 13 101 9 [1,4,0,8,2,0,0,0,6,0,7,3] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step25829 : Forces 13 101 9 [1,4,0,0,2,8,0,0,6,0,7,3] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step56861 : Forces 13 101 10 [1,4,0,0,2,0,8,0,6,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step175572 : Forces 13 101 12 [1,4,9,0,2,0,8,0,6,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step175573 : Forces 13 101 12 [1,4,9,11,2,0,8,0,6,0,7,3] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step175574 : Forces 13 101 12 [1,4,9,0,2,11,8,0,6,0,7,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step263637 : Forces 13 101 13 [1,4,9,0,2,0,8,11,6,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step263638 : Forces 13 101 13 [1,4,9,12,2,0,8,11,6,0,7,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step263639 : Forces 13 101 13 [1,4,9,0,2,12,8,11,6,0,7,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step263640 : Forces 13 101 13 [1,4,9,0,2,0,8,11,6,12,7,3] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step175575 : Forces 13 101 12 [1,4,9,0,2,0,8,11,6,0,7,3] [] Required := by
  refine splitGap ?_ step263637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263638⟩, True.intro⟩, step263639⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263641 : Forces 13 101 13 [1,4,9,0,2,0,8,0,6,11,7,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step263642 : Forces 13 101 13 [1,4,9,12,2,0,8,0,6,11,7,3] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step263643 : Forces 13 101 13 [1,4,9,0,2,12,8,0,6,11,7,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step263644 : Forces 13 101 13 [1,4,9,0,2,0,8,12,6,11,7,3] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step175576 : Forces 13 101 12 [1,4,9,0,2,0,8,0,6,11,7,3] [] Required := by
  refine splitGap ?_ step263641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263642⟩, True.intro⟩, step263643⟩, True.intro⟩, step263644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108950 : Forces 13 101 11 [1,4,9,0,2,0,8,0,6,0,7,3] [] Required := by
  refine splitGap ?_ step175572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175573⟩, True.intro⟩, step175574⟩, True.intro⟩, step175575⟩, True.intro⟩, step175576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56862 : Forces 13 101 10 [1,4,9,0,2,0,8,0,6,0,7,3] [] Required := by
  refine advance 10 12 ?_ step108950
  decide +kernel

theorem step56863 : Forces 13 101 10 [1,4,0,9,2,0,8,0,6,0,7,3] [] Required := by
  refine priced 10003 [(526,p 0x19314932520e4c9314398834518828c2),(527,p 0x1931492a4a0e44831439882c518828c2),(1052,p 0x5294)] ?_
  decide +kernel

theorem step263645 : Forces 13 101 13 [1,4,0,0,2,9,8,0,6,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step263646 : Forces 13 101 13 [1,4,12,0,2,9,8,0,6,0,7,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step353801 : Forces 13 101 14 [1,4,0,12,2,9,8,0,6,0,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step353802 : Forces 13 101 14 [1,4,13,12,2,9,8,0,6,0,7,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step353803 : Forces 13 101 14 [1,4,0,12,2,9,8,13,6,0,7,3] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step353804 : Forces 13 101 14 [1,4,0,12,2,9,8,0,6,13,7,3] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step263647 : Forces 13 101 13 [1,4,0,12,2,9,8,0,6,0,7,3] [] Required := by
  refine splitGap ?_ step353801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353802⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353803⟩, True.intro⟩, step353804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353805 : Forces 13 101 14 [1,4,0,0,2,9,8,12,6,0,7,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step353806 : Forces 13 101 14 [1,4,13,0,2,9,8,12,6,0,7,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step353807 : Forces 13 101 14 [1,4,0,13,2,9,8,12,6,0,7,3] [] Required := by
  refine priced 10005 [(500,p 0x326292314818a38c518528a3c718838c2),(167,p 0x19314918a40b51c528c3c718838c2)] ?_
  decide +kernel

theorem step353808 : Forces 13 101 14 [1,4,0,0,2,9,8,12,6,13,7,3] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step263648 : Forces 13 101 13 [1,4,0,0,2,9,8,12,6,0,7,3] [] Required := by
  refine splitGap ?_ step353805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353806⟩, step353807⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263649 : Forces 13 101 13 [1,4,0,0,2,9,8,0,6,12,7,3] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step175577 : Forces 13 101 12 [1,4,0,0,2,9,8,0,6,0,7,3] [] Required := by
  refine splitGap ?_ step263645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263646⟩, step263647⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263648⟩, True.intro⟩, step263649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108951 : Forces 13 101 11 [1,4,0,0,2,9,8,0,6,0,7,3] [] Required := by
  refine advance 4 6 ?_ step175577
  decide +kernel

theorem step56864 : Forces 13 101 10 [1,4,0,0,2,9,8,0,6,0,7,3] [] Required := by
  refine advance 10 12 ?_ step108951
  decide +kernel

theorem step56865 : Forces 13 101 10 [1,4,0,0,2,0,8,9,6,0,7,3] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step175578 : Forces 13 101 12 [1,4,0,0,2,0,8,0,6,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step175579 : Forces 13 101 12 [1,4,11,0,2,0,8,0,6,9,7,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step263650 : Forces 13 101 13 [1,4,0,11,2,0,8,0,6,9,7,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step263651 : Forces 13 101 13 [1,4,12,11,2,0,8,0,6,9,7,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step263652 : Forces 13 101 13 [1,4,0,11,2,12,8,0,6,9,7,3] [] Required := by
  refine collision 3 6 8 12 25 ?_
  decide +kernel

theorem step263653 : Forces 13 101 13 [1,4,0,11,2,0,8,12,6,9,7,3] [] Required := by
  refine priced 9997 [(241,p 0x4c8314418834518828c2),(602,p 0x44831441882c518828c2),(241,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step175580 : Forces 13 101 12 [1,4,0,11,2,0,8,0,6,9,7,3] [] Required := by
  refine splitGap ?_ step263650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263651⟩, True.intro⟩, True.intro⟩, step263652⟩, True.intro⟩, step263653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175581 : Forces 13 101 12 [1,4,0,0,2,11,8,0,6,9,7,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step175582 : Forces 13 101 12 [1,4,0,0,2,0,8,11,6,9,7,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step108952 : Forces 13 101 11 [1,4,0,0,2,0,8,0,6,9,7,3] [] Required := by
  refine splitGap ?_ step175578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175579⟩, step175580⟩, True.intro⟩, step175581⟩, True.intro⟩, step175582⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56866 : Forces 13 101 10 [1,4,0,0,2,0,8,0,6,9,7,3] [] Required := by
  refine advance 10 12 ?_ step108952
  decide +kernel

theorem step25830 : Forces 13 101 9 [1,4,0,0,2,0,8,0,6,0,7,3] [] Required := by
  refine splitGap ?_ step56861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56862⟩, step56863⟩, True.intro⟩, step56864⟩, True.intro⟩, step56865⟩, True.intro⟩, step56866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25831 : Forces 13 101 9 [1,4,0,0,2,0,0,8,6,0,7,3] [] Required := by
  refine priced 10 [(1,p 0x32629231482a992628d34518828c2)] ?_
  decide +kernel

theorem step56867 : Forces 13 101 10 [1,4,0,0,2,0,0,0,6,8,7,3] [9] Required := by
  refine priced 18 [(1,p 0xca6990628f2c518828c2),(1,p 0x9a688e628d24418820c2),(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step56868 : Forces 13 101 10 [1,4,9,0,2,0,0,0,6,8,7,3] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step56869 : Forces 13 101 10 [1,4,0,9,2,0,0,0,6,8,7,3] [] Required := by
  refine priced 10000 [(556,p 0x65344831439882c518828c2),(555,p 0x5d344831439882c518828c2),(556,p 0x2279a318a)] ?_
  decide +kernel

theorem step56870 : Forces 13 101 10 [1,4,0,0,2,9,0,0,6,8,7,3] [] Required := by
  refine priced 10002 [(513,p 0x65524e612728f34618830c2),(769,p 0x5511ce60e728d1c318818c2),(256,p 0x4cf1ce60e728b1c318818c2),(257,p 0x2278e730b1c318818c2)] ?_
  decide +kernel

theorem step56871 : Forces 13 101 10 [1,4,0,0,2,0,9,0,6,8,7,3] [] Required := by
  refine priced 10002 [(741,p 0x64a41c88e628f2c518828c2),(370,p 0x4c841c78e628d1c318818c2),(741,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step56872 : Forces 13 101 10 [1,4,0,0,2,0,0,9,6,8,7,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step25832 : Forces 13 101 9 [1,4,0,0,2,0,0,0,6,8,7,3] [] Required := by
  refine splitGap ?_ step56867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56868⟩, step56869⟩, True.intro⟩, step56870⟩, step56871⟩, step56872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11696 : Forces 13 101 8 [1,4,0,0,2,0,0,0,6,0,7,3] [] Required := by
  refine splitGap ?_ step25826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25827⟩, step25828⟩, True.intro⟩, step25829⟩, step25830⟩, step25831⟩, True.intro⟩, step25832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4938 : Forces 13 101 7 [1,4,0,0,2,0,0,0,6,0,0,3] [] Required := by
  refine splitGap ?_ step11689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11690⟩, step11691⟩, True.intro⟩, step11692⟩, step11693⟩, step11694⟩, True.intro⟩, step11695⟩, step11696⟩, True.intro⟩
  decide +kernel

end Pure13L101
