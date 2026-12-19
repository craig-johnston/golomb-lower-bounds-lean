import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13201 : Forces 13 101 8 [1,5,0,0,0,4,0,0,2,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc44f2c518828c2),(1,p 0x1964c5249a641cc3cd24418820c2),(1,p 0x64c5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step13202 : Forces 13 101 8 [1,5,7,0,0,4,0,0,2,0,0,3] [] Required := by
  refine priced 10001 [(109,p 0xcb2629265324e61e78c41862083102),(108,p 0xcb2629255324e61e78c41862083102),(870,p 0xcb2629255324e61e68a41842082102),(1087,p 0xcaa52924cf1ce61a2108)] ?_
  decide +kernel

theorem step13203 : Forces 13 101 8 [1,5,0,7,0,4,0,0,2,0,0,3] [] Required := by
  refine priced 17 [(1,p 0xcb2629265524e61e394834518828c2),(1,p 0xcb2629255324e61e39482c418820c2)] ?_
  decide +kernel

theorem step28779 : Forces 13 101 9 [1,5,0,0,7,4,0,0,2,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f2c518828c2),(1,p 0xcb262924d320e60e728d24418820c2),(1,p 0x19314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step28780 : Forces 13 101 9 [1,5,8,0,7,4,0,0,2,0,0,3] [] Required := by
  refine priced 9998 [(714,p 0x659314932a92730939478c41862083102),(715,p 0x32a94a4933c73982108),(714,p 0x1954a52439ce)] ?_
  decide +kernel

theorem step28781 : Forces 13 101 9 [1,5,0,8,7,4,0,0,2,0,0,3] [] Required := by
  refine priced 9998 [(833,p 0x659314932a92730939439c834618830c2),(834,p 0x1954a52439ce)] ?_
  decide +kernel

theorem step28782 : Forces 13 101 9 [1,5,0,0,7,4,8,0,2,0,0,3] [] Required := by
  refine priced 9998 [(649,p 0x6593149325a0e290612828f3c618830c2),(390,p 0x6592d4912840b1c318818c2),(130,p 0x65529491084091c318818c2)] ?_
  decide +kernel

theorem step28783 : Forces 13 101 9 [1,5,0,0,7,4,0,8,2,0,0,3] [] Required := by
  refine priced 10000 [(318,p 0x659314918a41528e612729134618830c2),(186,p 0x659314918a41528e612728d34518828c2),(239,p 0x659314918a41524e610728d34518828c2),(185,p 0x659314918a41524e610728d2c418820c2),(213,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step28784 : Forces 13 101 9 [1,5,0,0,7,4,0,0,2,8,0,3] [] Required := by
  refine priced 9999 [(103,p 0x64c5a862d265928e614728f34618830c2),(464,p 0x64c5a862d265528e612728f34618830c2),(309,p 0x64c5a862d254f1ce60e728d24318818c2),(258,p 0x64c5a862d254f1ce60e728b24318818c2),(309,p 0x64c5a862d24cf1ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step28785 : Forces 13 101 9 [1,5,0,0,7,4,0,0,2,0,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step13204 : Forces 13 101 8 [1,5,0,0,7,4,0,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step28779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28780⟩, step28781⟩, True.intro⟩, True.intro⟩, step28782⟩, step28783⟩, True.intro⟩, step28784⟩, step28785⟩, True.intro⟩
  decide +kernel

theorem step28786 : Forces 13 101 9 [1,5,0,0,0,4,7,0,2,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step28787 : Forces 13 101 9 [1,5,8,0,0,4,7,0,2,0,0,3] [] Required := by
  refine priced 8 [(1,p 0x6593149264a0e25061e68a41842082102),(1,p 0xcaa529225081a2108)] ?_
  decide +kernel

theorem step28788 : Forces 13 101 9 [1,5,0,8,0,4,7,0,2,0,0,3] [] Required := by
  refine priced 7 [(1,p 0x65931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step28789 : Forces 13 101 9 [1,5,0,0,8,4,7,0,2,0,0,3] [] Required := by
  refine priced 9997 [(217,p 0x659314932620e31061482933c718838c2),(435,p 0x659314932520e290612828f3c618830c2),(652,p 0x1954a52418c6),(435,p 0x64a52818c6)] ?_
  decide +kernel

theorem step28790 : Forces 13 101 9 [1,5,0,0,0,4,7,8,2,0,0,3] [] Required := by
  refine priced 10002 [(441,p 0x1964c52462904cf34618820c2),(147,p 0x1964c52462903cd24418820c2),(687,p 0xcb262923cd24418820c2),(49,p 0xcb262923cd1c318818c2),(147,p 0x1954a524314a1c318818c2)] ?_
  decide +kernel

theorem step28791 : Forces 13 101 9 [1,5,0,0,0,4,7,0,2,8,0,3] [] Required := by
  refine priced 10002 [(833,p 0x64c5a862d254941c4a0c3cd24418820c2),(834,p 0x3262d431692a4a0e3cd24418820c2)] ?_
  decide +kernel

theorem step28792 : Forces 13 101 9 [1,5,0,0,0,4,7,0,2,0,8,3] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step13205 : Forces 13 101 8 [1,5,0,0,0,4,7,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step28786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28787⟩, step28788⟩, step28789⟩, True.intro⟩, True.intro⟩, step28790⟩, True.intro⟩, step28791⟩, step28792⟩, True.intro⟩
  decide +kernel

theorem step13206 : Forces 13 101 8 [1,5,0,0,0,4,0,7,2,0,0,3] [] Required := by
  refine priced 10001 [(652,p 0xcb2629231482a49cc4cf34518828c2),(218,p 0xcb2629231482649cc3cd2c418820c2),(217,p 0xcb2629229482649cc34d24418820c2),(652,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step13207 : Forces 13 101 8 [1,5,0,0,0,4,0,0,2,7,0,3] [] Required := by
  refine priced 10002 [(135,p 0xc98b50c5a4caa51cc4cf34618830c2),(61,p 0xc98b50c5a4aaa49cc3cd2c418820c2),(649,p 0xc98b50c5a4aa641cc3cd2c418820c2),(49,p 0xc98b50c5a4aa639cc3cd2c418820c2),(61,p 0xc98b50c5a4aa639cc3cd24418820c2),(587,p 0xc98b50c5a4aa639cc3cd24318818c2),(61,p 0xc98b50c5a4aa639cc3cb24318818c2),(37,p 0x64b5a899e39cc3491c318818c2)] ?_
  decide +kernel

theorem step28793 : Forces 13 101 9 [1,5,0,0,0,4,0,0,2,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step61341 : Forces 13 101 10 [1,5,8,0,0,4,0,0,2,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step61342 : Forces 13 101 10 [1,5,8,9,0,4,0,0,2,0,7,3] [] Required := by
  refine priced 9999 [(667,p 0x1931492e992730f18a40c51852882942),(666,p 0x64c524aa649cc3c62902946)] ?_
  decide +kernel

theorem step61343 : Forces 13 101 10 [1,5,8,0,9,4,0,0,2,0,7,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step61344 : Forces 13 101 10 [1,5,8,0,0,4,9,0,2,0,7,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step61345 : Forces 13 101 10 [1,5,8,0,0,4,0,9,2,0,7,3] [] Required := by
  refine priced 9998 [(357,p 0x19314918a41528e62678c41862083102),(357,p 0x19314916a41324e61e68a41842082102),(357,p 0x19314914a41324e61e68a41842082102),(358,p 0xa94a48f1ce61a2108)] ?_
  decide +kernel

theorem step61346 : Forces 13 101 10 [1,5,8,0,0,4,0,0,2,9,7,3] [] Required := by
  refine priced 3 [(1,p 0x4d11ce61a2908)] ?_
  decide +kernel

theorem step28794 : Forces 13 101 9 [1,5,8,0,0,4,0,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step61341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61342⟩, step61343⟩, True.intro⟩, step61344⟩, step61345⟩, True.intro⟩, step61346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61347 : Forces 13 101 10 [1,5,0,8,0,4,0,0,2,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step61348 : Forces 13 101 10 [1,5,9,8,0,4,0,0,2,0,7,3] [] Required := by
  refine priced 9999 [(667,p 0x1931492e992730f18a40c51852882942),(666,p 0x64c524aa649cc3c62902946)] ?_
  decide +kernel

theorem step61349 : Forces 13 101 10 [1,5,0,8,9,4,0,0,2,0,7,3] [] Required := by
  refine priced 9999 [(571,p 0x19314932a94730939439c834618830c2),(286,p 0x1931492a992730739439c82c418820c2),(286,p 0xc98a4933c739839ca24318818c2)] ?_
  decide +kernel

theorem step61350 : Forces 13 101 10 [1,5,0,8,0,4,9,0,2,0,7,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step61351 : Forces 13 101 10 [1,5,0,8,0,4,0,9,2,0,7,3] [] Required := by
  refine priced 50 [(1,p 0x19314918a41524e626394834618830c2),(1,p 0x19314918a41524e626394834518828c2),(2,p 0x19314916a41324e61e31482c418820c2),(2,p 0x19314914a41324e61e31482c418820c2)] ?_
  decide +kernel

theorem step61352 : Forces 13 101 10 [1,5,0,8,0,4,0,0,2,9,7,3] [] Required := by
  refine priced 9998 [(256,p 0x65524e61e39482c418820c2),(1282,p 0x5531ce61e314824418820c2),(513,p 0x99e39cc34529018c6),(257,p 0x739c294a)] ?_
  decide +kernel

theorem step28795 : Forces 13 101 9 [1,5,0,8,0,4,0,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step61347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61348⟩, True.intro⟩, step61349⟩, True.intro⟩, step61350⟩, step61351⟩, True.intro⟩, step61352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61353 : Forces 13 101 10 [1,5,0,0,8,4,0,0,2,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step182026 : Forces 13 101 12 [1,5,9,0,8,4,0,0,2,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step182027 : Forces 13 101 12 [1,5,9,11,8,4,0,0,2,0,7,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step182028 : Forces 13 101 12 [1,5,9,0,8,4,11,0,2,0,7,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step182029 : Forces 13 101 12 [1,5,9,0,8,4,0,11,2,0,7,3] [] Required := by
  refine priced 10004 [(667,p 0xc98a48c520a94730939478c41862083102),(1000,p 0x2a52923c73982108),(333,p 0x54a5242108)] ?_
  decide +kernel

theorem step182030 : Forces 13 101 12 [1,5,9,0,8,4,0,0,2,11,7,3] [] Required := by
  refine priced 10002 [(417,p 0x2a88e730739468c41852082902),(2500,p 0x134473982908),(416,p 0x133c73982908)] ?_
  decide +kernel

theorem step114073 : Forces 13 101 11 [1,5,9,0,8,4,0,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step182026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182027⟩, True.intro⟩, True.intro⟩, step182028⟩, step182029⟩, True.intro⟩, step182030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61354 : Forces 13 101 10 [1,5,9,0,8,4,0,0,2,0,7,3] [] Required := by
  refine advance 10 12 ?_ step114073
  decide +kernel

theorem step61355 : Forces 13 101 10 [1,5,0,9,8,4,0,0,2,0,7,3] [] Required := by
  refine priced 9999 [(571,p 0x19314932a94730939439c834618830c2),(286,p 0x1931492a992730739439c82c418820c2),(286,p 0xc98a4933c739839ca24318818c2)] ?_
  decide +kernel

theorem step182031 : Forces 13 101 12 [1,5,0,0,8,4,9,0,2,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step408834 : Forces 13 101 15 [1,5,11,0,8,4,9,0,2,0,7,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step408835 : Forces 13 101 15 [1,5,11,14,8,4,9,0,2,0,7,3] [] Required := by
  refine priced 10001 [(435,p 0x64c524c9483894184a0a),(435,p 0x32629254941c4a0c),(434,p 0x193149264a0e)] ?_
  decide +kernel

theorem step408836 : Forces 13 101 15 [1,5,11,0,8,4,9,14,2,0,7,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step408837 : Forces 13 101 15 [1,5,11,0,8,4,9,0,2,14,7,3] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step358698 : Forces 13 101 14 [1,5,11,0,8,4,9,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step408834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408835⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408836⟩, True.intro⟩, step408837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269783 : Forces 13 101 13 [1,5,11,0,8,4,9,0,2,0,7,3] [] Required := by
  refine advance 5 7 ?_ step358698
  decide +kernel

theorem step182032 : Forces 13 101 12 [1,5,11,0,8,4,9,0,2,0,7,3] [] Required := by
  refine advance 4 6 ?_ step269783
  decide +kernel

theorem step182033 : Forces 13 101 12 [1,5,0,11,8,4,9,0,2,0,7,3] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step182034 : Forces 13 101 12 [1,5,0,0,8,4,9,11,2,0,7,3] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step182035 : Forces 13 101 12 [1,5,0,0,8,4,9,0,2,11,7,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step114074 : Forces 13 101 11 [1,5,0,0,8,4,9,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step182031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182032⟩, step182033⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182034⟩, True.intro⟩, step182035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61356 : Forces 13 101 10 [1,5,0,0,8,4,9,0,2,0,7,3] [] Required := by
  refine advance 10 12 ?_ step114074
  decide +kernel

theorem step61357 : Forces 13 101 10 [1,5,0,0,8,4,0,9,2,0,7,3] [] Required := by
  refine priced 10 [(1,p 0x19314918a41524e612728d34518828c2)] ?_
  decide +kernel

theorem step61358 : Forces 13 101 10 [1,5,0,0,8,4,0,0,2,9,7,3] [] Required := by
  refine priced 3 [(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step28796 : Forces 13 101 9 [1,5,0,0,8,4,0,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step61353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61354⟩, step61355⟩, True.intro⟩, True.intro⟩, step61356⟩, step61357⟩, True.intro⟩, step61358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61359 : Forces 13 101 10 [1,5,0,0,0,4,8,0,2,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step182036 : Forces 13 101 12 [1,5,9,0,0,4,8,0,2,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step182037 : Forces 13 101 12 [1,5,9,11,0,4,8,0,2,0,7,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step182038 : Forces 13 101 12 [1,5,9,0,11,4,8,0,2,0,7,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step182039 : Forces 13 101 12 [1,5,9,0,0,4,8,11,2,0,7,3] [] Required := by
  refine priced 9997 [(588,p 0x64c524629029472668a41842082102),(588,p 0x32629229481e68841842082102),(2353,p 0x162108)] ?_
  decide +kernel

theorem step182040 : Forces 13 101 12 [1,5,9,0,0,4,8,0,2,11,7,3] [] Required := by
  refine priced 5 [(1,p 0x264a0e21061e58841842082102),(1,p 0x294a)] ?_
  decide +kernel

theorem step114075 : Forces 13 101 11 [1,5,9,0,0,4,8,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step182036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182037⟩, step182038⟩, True.intro⟩, True.intro⟩, step182039⟩, True.intro⟩, step182040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61360 : Forces 13 101 10 [1,5,9,0,0,4,8,0,2,0,7,3] [] Required := by
  refine advance 10 12 ?_ step114075
  decide +kernel

theorem step61361 : Forces 13 101 10 [1,5,0,9,0,4,8,0,2,0,7,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step182041 : Forces 13 101 12 [1,5,0,0,9,4,8,0,2,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step408838 : Forces 13 101 15 [1,5,11,0,9,4,8,0,2,0,7,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step434177 : Forces 13 101 16 [1,5,11,14,9,4,8,0,2,0,7,3] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step434178 : Forces 13 101 16 [1,5,11,14,9,4,8,15,2,0,7,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step434179 : Forces 13 101 16 [1,5,11,14,9,4,8,0,2,15,7,3] [] Required := by
  refine collision 2 4 9 12 25 ?_
  decide +kernel

theorem step408839 : Forces 13 101 15 [1,5,11,14,9,4,8,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step434177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434178⟩, True.intro⟩, step434179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408840 : Forces 13 101 15 [1,5,11,0,9,4,8,14,2,0,7,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step408841 : Forces 13 101 15 [1,5,11,0,9,4,8,0,2,14,7,3] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step358699 : Forces 13 101 14 [1,5,11,0,9,4,8,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step408838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408839⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408840⟩, True.intro⟩, step408841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269784 : Forces 13 101 13 [1,5,11,0,9,4,8,0,2,0,7,3] [] Required := by
  refine advance 4 6 ?_ step358699
  decide +kernel

theorem step182042 : Forces 13 101 12 [1,5,11,0,9,4,8,0,2,0,7,3] [] Required := by
  refine advance 5 7 ?_ step269784
  decide +kernel

theorem step182043 : Forces 13 101 12 [1,5,0,11,9,4,8,0,2,0,7,3] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step182044 : Forces 13 101 12 [1,5,0,0,9,4,8,11,2,0,7,3] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step182045 : Forces 13 101 12 [1,5,0,0,9,4,8,0,2,11,7,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step114076 : Forces 13 101 11 [1,5,0,0,9,4,8,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step182041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182042⟩, step182043⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182044⟩, True.intro⟩, step182045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61362 : Forces 13 101 10 [1,5,0,0,9,4,8,0,2,0,7,3] [] Required := by
  refine advance 10 12 ?_ step114076
  decide +kernel

theorem step61363 : Forces 13 101 10 [1,5,0,0,0,4,8,9,2,0,7,3] [] Required := by
  refine priced 9999 [(177,p 0x19314918a40c51c5a8c4d33c618830c2),(354,p 0x64c52452904cd24418820c2),(796,p 0x3262923cd24418820c2),(266,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step61364 : Forces 13 101 10 [1,5,0,0,0,4,8,0,2,9,7,3] [] Required := by
  refine priced 3 [(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step28797 : Forces 13 101 9 [1,5,0,0,0,4,8,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step61359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61360⟩, step61361⟩, step61362⟩, True.intro⟩, True.intro⟩, step61363⟩, True.intro⟩, step61364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28798 : Forces 13 101 9 [1,5,0,0,0,4,0,8,2,0,7,3] [] Required := by
  refine collision 7 9 10 12 10 ?_
  decide +kernel

theorem step28799 : Forces 13 101 9 [1,5,0,0,0,4,0,0,2,8,7,3] [] Required := by
  refine collision 8 10 10 12 10 ?_
  decide +kernel

theorem step13208 : Forces 13 101 8 [1,5,0,0,0,4,0,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step28793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28794⟩, step28795⟩, step28796⟩, True.intro⟩, step28797⟩, step28798⟩, True.intro⟩, step28799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6166 : Forces 13 101 7 [1,5,0,0,0,4,0,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step13201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13202⟩, step13203⟩, step13204⟩, True.intro⟩, step13205⟩, step13206⟩, True.intro⟩, step13207⟩, step13208⟩, True.intro⟩
  decide +kernel

theorem step2376 : Forces 13 101 6 [1,5,0,0,0,4,0,0,2,0,0,3] [] Required := by
  refine advance 0 2 ?_ step6166
  decide +kernel

theorem step6167 : Forces 13 101 7 [1,0,5,0,0,4,0,0,2,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc44f1483162882),(1,p 0x1964c5249a641cc3cd1083122082),(1,p 0x19314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step6168 : Forces 13 101 7 [1,6,5,0,0,4,0,0,2,0,0,3] [] Required := by
  refine priced 10001 [(417,p 0xcb2629255324e61e68c41852082902),(833,p 0xcb2629255324e61e68a41842082102),(625,p 0x32a94a4933c7398314a),(1250,p 0x5ad6)] ?_
  decide +kernel

theorem step6169 : Forces 13 101 7 [1,0,5,6,0,4,0,0,2,0,0,3] [] Required := by
  refine priced 500 [(18,p 0xcb2629265324e61e394818a3162882),(6,p 0xcb2629255324e61e394818a3162882),(10,p 0xcb2629255324e61e314818a3122082),(8,p 0xcb2629255324e61e314814a3122082),(10,p 0xcb262924d324e61e314814a3122082),(2,p 0x659314926990730f18a4122082),(8,p 0x659314926990730d18a4122082),(10,p 0x6592d4926990730d18a4122082),(5,p 0x62d64cf1ce60e1882)] ?_
  decide +kernel

theorem step6170 : Forces 13 101 7 [1,0,5,0,6,4,0,0,2,0,0,3] [] Required := by
  refine priced 9999 [(642,p 0xcb2629265524e612728f1c831a3082),(336,p 0xcb262924d31ce60e728b10830e1882),(28,p 0x195ca52499e39cc1ce50e1882),(419,p 0x32b94a4931ce70e1882),(28,p 0x32a94a4931ce70e1882),(83,p 0xcaa52921ce70e1882)] ?_
  decide +kernel

theorem step6171 : Forces 13 101 7 [1,0,5,0,0,4,6,0,2,0,0,3] [] Required := by
  refine priced 10005 [(164,p 0xcb2629264b41c520c4cf1c831a3082),(1018,p 0xcb262924c941c4a0c3cd1483122082),(36,p 0xcb262924c941c4a0c3cb10830e1882),(200,p 0xcb262924c941c4a0c3c910830e1882),(37,p 0xcb262924c941c420c3c910830e1882),(290,p 0x32529418a50e1882)] ?_
  decide +kernel

theorem step6172 : Forces 13 101 7 [1,0,5,0,0,4,0,6,2,0,0,3] [] Required := by
  refine priced 9997 [(882,p 0xcb2629231482a49cc4cd1883162882),(147,p 0xcb262922d482649cc3491083122082),(295,p 0x62d61ce70e1882)] ?_
  decide +kernel

theorem step6173 : Forces 13 101 7 [1,0,5,0,0,4,0,0,2,6,0,3] [] Required := by
  refine priced 10000 [(165,p 0xc98b50c5a4cb259cc54f1c831a3082),(334,p 0xc98b50c5a4caa51cc3cd1883162882),(96,p 0xc98b50c5a4aa641cc3cd1483122082),(328,p 0xc98b50c5a4aa641cc3cd1083122082),(25,p 0xc98b50c5a49a641cc3cd1083122082),(96,p 0xc98b50c5a499e39cc3cd1083122082),(328,p 0xc98b50c5a499e39cc34b10830e1882),(274,p 0x2d6b1e39cc18a50e1882)] ?_
  decide +kernel

theorem step13209 : Forces 13 101 8 [1,0,5,0,0,4,0,0,2,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step13210 : Forces 13 101 8 [1,7,5,0,0,4,0,0,2,0,6,3] [] Required := by
  refine priced 9 [(1,p 0x32629255324e61e68c41842082102),(1,p 0x2a52924cf1ce61a2108)] ?_
  decide +kernel

theorem step13211 : Forces 13 101 8 [1,0,5,7,0,4,0,0,2,0,6,3] [] Required := by
  refine priced 10003 [(1429,p 0x32629255324e61e314818a3122082),(714,p 0xa1082)] ?_
  decide +kernel

theorem step13212 : Forces 13 101 8 [1,0,5,0,7,4,0,0,2,0,6,3] [] Required := by
  refine priced 10004 [(75,p 0x32629265728e612728f1c831a3082),(447,p 0x32629265524e612728f1c831a3082),(150,p 0x32629265524e612728f1883162882),(149,p 0x3262924cf1ce60e728910830e1882),(746,p 0x5ca52499e39cc10840e1882)] ?_
  decide +kernel

theorem step13213 : Forces 13 101 8 [1,0,5,0,0,4,7,0,2,0,6,3] [] Required := by
  refine priced 10000 [(174,p 0x32629264b41c520c4cf1c831a3082),(896,p 0x3262924c941c4a0c3cd1483122082),(398,p 0x3262924c941c420c3cb10830e1882),(49,p 0x172949264a0e3c910830e1882),(274,p 0x14a50e1882)] ?_
  decide +kernel

theorem step13214 : Forces 13 101 8 [1,0,5,0,0,4,0,7,2,0,6,3] [] Required := by
  refine collision 7 9 10 12 9 ?_
  decide +kernel

theorem step13215 : Forces 13 101 8 [1,0,5,0,0,4,0,0,2,7,6,3] [] Required := by
  refine collision 8 10 10 12 9 ?_
  decide +kernel

theorem step6174 : Forces 13 101 7 [1,0,5,0,0,4,0,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step13209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13210⟩, True.intro⟩, step13211⟩, step13212⟩, True.intro⟩, step13213⟩, step13214⟩, True.intro⟩, step13215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2377 : Forces 13 101 6 [1,0,5,0,0,4,0,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step6167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6168⟩, True.intro⟩, step6169⟩, step6170⟩, True.intro⟩, step6171⟩, step6172⟩, True.intro⟩, step6173⟩, step6174⟩, True.intro⟩
  decide +kernel

theorem step2378 : Forces 13 101 6 [1,0,0,5,0,4,0,0,2,0,0,3] [] Required := by
  refine priced 10001 [(417,p 0x1964c524ca649cc3c72906962082),(416,p 0x1964c524ba649cc3c72906922082),(417,p 0x1964c524aa649cc3c72905922082),(1042,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step2379 : Forces 13 101 6 [1,0,0,0,5,4,0,0,2,0,0,3] [] Required := by
  refine priced 10003 [(674,p 0x1964c524caa51cc24e51e69a3082),(77,p 0x1964c524aa649cc20e51a48e1882),(311,p 0x1964c52499e39cc1ce51a38e1882),(182,p 0x3252943c739838a1082),(492,p 0xc5ac38a1082),(181,p 0x316b0a1082)] ?_
  decide +kernel

theorem step2380 : Forces 13 101 6 [1,0,0,0,0,4,5,0,2,0,0,3] [] Required := by
  refine priced 10002 [(588,p 0x1964c524a92838941889e5922082),(883,p 0x1964c524992838941879a4922082),(294,p 0x32a94a48729438a1082),(294,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step2381 : Forces 13 101 6 [1,0,0,0,0,4,0,5,2,0,0,3] [] Required := by
  refine priced 10002 [(128,p 0x1964c524629054939899a69a3082),(769,p 0x1964c52462904c939899a6922082),(129,p 0x1964c52462904c939889a5922082),(128,p 0x1964a52452904c939869a4922082),(641,p 0x316b1238a1082)] ?_
  decide +kernel

theorem step2382 : Forces 13 101 6 [1,0,0,0,0,4,0,0,2,5,0,3] [] Required := by
  refine priced 9999 [(241,p 0x19316a18b49954a39899e69a3082),(60,p 0x19316a18b49954939879a4922082),(301,p 0x19316a18b49554939879a4922082),(61,p 0x19316a18b4954c939879a4922082),(361,p 0x19316a18b4954c839879a4922082),(181,p 0x19316a18b4953c739879a48e1882),(361,p 0x19316a18b4933c739879a48e1882)] ?_
  decide +kernel

end Pure13L101
