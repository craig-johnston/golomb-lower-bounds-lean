import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13231 : Forces 13 101 8 [1,5,0,0,0,0,4,0,2,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x1964c524c92839344f2c518828c2),(1,p 0x1964c52499283913cd24418820c2),(1,p 0x64c528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step28802 : Forces 13 101 9 [1,5,7,0,0,0,4,0,2,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a278a41852082902),(1,p 0xcb262924c941c89e68841842082102),(1,p 0x3262944c841c79a2908)] ?_
  decide +kernel

theorem step28803 : Forces 13 101 9 [1,5,7,8,0,0,4,0,2,0,0,3] [] Required := by
  refine priced 10 [(1,p 0x1964c52499283913c52902946),(1,p 0x1964a52499283913c52902946)] ?_
  decide +kernel

theorem step61378 : Forces 13 101 10 [1,5,7,0,8,0,4,0,2,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step61379 : Forces 13 101 10 [1,5,7,9,8,0,4,0,2,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step61380 : Forces 13 101 10 [1,5,7,0,8,9,4,0,2,0,0,3] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step61381 : Forces 13 101 10 [1,5,7,0,8,0,4,9,2,0,0,3] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step61382 : Forces 13 101 10 [1,5,7,0,8,0,4,0,2,9,0,3] [] Required := by
  refine priced 10002 [(952,p 0x3262d431692a520e4c731468a41852082902),(477,p 0xc98b50c5a4a92838f1cc5162106),(1428,p 0xb5ac318c)] ?_
  decide +kernel

theorem step61383 : Forces 13 101 10 [1,5,7,0,8,0,4,0,2,0,9,3] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step28804 : Forces 13 101 9 [1,5,7,0,8,0,4,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step61378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61379⟩, True.intro⟩, step61380⟩, True.intro⟩, step61381⟩, True.intro⟩, step61382⟩, step61383⟩, True.intro⟩
  decide +kernel

theorem step28805 : Forces 13 101 9 [1,5,7,0,0,8,4,0,2,0,0,3] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step28806 : Forces 13 101 9 [1,5,7,0,0,0,4,8,2,0,0,3] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step28807 : Forces 13 101 9 [1,5,7,0,0,0,4,0,2,8,0,3] [] Required := by
  refine priced 10003 [(556,p 0x64c5a862d254a41c99e58a41842082102),(555,p 0x64c5a862d254941c79e58a41842082102),(556,p 0x64c5a862d254941c79e58841842082102),(555,p 0x6962108)] ?_
  decide +kernel

theorem step61384 : Forces 13 101 10 [1,5,7,0,0,0,4,0,2,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step61385 : Forces 13 101 10 [1,5,7,9,0,0,4,0,2,0,8,3] [] Required := by
  refine priced 10001 [(909,p 0x1931492a4a0e4cf18a40a51852882942),(455,p 0x3262924c941c79a2948),(454,p 0x2a52924c941c79a2948)] ?_
  decide +kernel

theorem step114108 : Forces 13 101 11 [1,5,7,0,9,0,4,0,2,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step114109 : Forces 13 101 11 [1,5,7,10,9,0,4,0,2,0,8,3] [] Required := by
  refine priced 10000 [(630,p 0x32629264a41c99262873103186),(236,p 0x1931492a4a0e3c73143988),(79,p 0x193149264a0e3c73143988),(236,p 0x193149264a0e3c73143188)] ?_
  decide +kernel

theorem step434181 : Forces 13 101 16 [1,5,7,0,9,10,4,0,2,0,8,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step434182 : Forces 13 101 16 [1,5,7,15,9,10,4,0,2,0,8,3] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c)] ?_
  decide +kernel

theorem step434183 : Forces 13 101 16 [1,5,7,0,9,10,4,15,2,0,8,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step434184 : Forces 13 101 16 [1,5,7,0,9,10,4,0,2,15,8,3] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step408847 : Forces 13 101 15 [1,5,7,0,9,10,4,0,2,0,8,3] [] Required := by
  refine splitGap ?_ step434181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434182⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434183⟩, True.intro⟩, step434184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358702 : Forces 13 101 14 [1,5,7,0,9,10,4,0,2,0,8,3] [] Required := by
  refine advance 5 7 ?_ step408847
  decide +kernel

theorem step269832 : Forces 13 101 13 [1,5,7,0,9,10,4,0,2,0,8,3] [] Required := by
  refine advance 0 3 ?_ step358702
  decide +kernel

theorem step182098 : Forces 13 101 12 [1,5,7,0,9,10,4,0,2,0,8,3] [] Required := by
  refine advance 1 3 ?_ step269832
  decide +kernel

theorem step114110 : Forces 13 101 11 [1,5,7,0,9,10,4,0,2,0,8,3] [] Required := by
  refine advance 10 12 ?_ step182098
  decide +kernel

theorem step114111 : Forces 13 101 11 [1,5,7,0,9,0,4,10,2,0,8,3] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step114112 : Forces 13 101 11 [1,5,7,0,9,0,4,0,2,10,8,3] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step61386 : Forces 13 101 10 [1,5,7,0,9,0,4,0,2,0,8,3] [] Required := by
  refine splitGap ?_ step114108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114109⟩, True.intro⟩, step114110⟩, True.intro⟩, step114111⟩, True.intro⟩, step114112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61387 : Forces 13 101 10 [1,5,7,0,0,9,4,0,2,0,8,3] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step61388 : Forces 13 101 10 [1,5,7,0,0,0,4,9,2,0,8,3] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step61389 : Forces 13 101 10 [1,5,7,0,0,0,4,0,2,9,8,3] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step28808 : Forces 13 101 9 [1,5,7,0,0,0,4,0,2,0,8,3] [] Required := by
  refine splitGap ?_ step61384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61385⟩, step61386⟩, step61387⟩, True.intro⟩, step61388⟩, True.intro⟩, step61389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13232 : Forces 13 101 8 [1,5,7,0,0,0,4,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step28802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28803⟩, step28804⟩, step28805⟩, True.intro⟩, step28806⟩, True.intro⟩, step28807⟩, step28808⟩, True.intro⟩
  decide +kernel

theorem step13233 : Forces 13 101 8 [1,5,0,7,0,0,4,0,2,0,0,3] [] Required := by
  refine priced 16 [(1,p 0xcb2629254a41c99e39482c518828c2),(1,p 0xcb2629254a41c99e39482c418820c2)] ?_
  decide +kernel

theorem step28809 : Forces 13 101 9 [1,5,0,0,7,0,4,0,2,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step61390 : Forces 13 101 10 [1,5,8,0,7,0,4,0,2,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step61391 : Forces 13 101 10 [1,5,8,9,7,0,4,0,2,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step61392 : Forces 13 101 10 [1,5,8,0,7,9,4,0,2,0,0,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step61393 : Forces 13 101 10 [1,5,8,0,7,0,4,9,2,0,0,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step61394 : Forces 13 101 10 [1,5,8,0,7,0,4,0,2,9,0,3] [] Required := by
  refine priced 10002 [(952,p 0x3262d431692a520e4c731468a41852082902),(477,p 0xc98b50c5a4a92838f1cc5162106),(1428,p 0xb5ac318c)] ?_
  decide +kernel

theorem step114113 : Forces 13 101 11 [1,5,8,0,7,0,4,0,2,0,9,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step114114 : Forces 13 101 11 [1,5,8,10,7,0,4,0,2,0,9,3] [] Required := by
  refine priced 10000 [(630,p 0x32629264a41c99262873103186),(236,p 0x1931492a4a0e3c73143988),(79,p 0x193149264a0e3c73143988),(236,p 0x193149264a0e3c73143188)] ?_
  decide +kernel

theorem step114115 : Forces 13 101 11 [1,5,8,0,7,10,4,0,2,0,9,3] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step114116 : Forces 13 101 11 [1,5,8,0,7,0,4,10,2,0,9,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step114117 : Forces 13 101 11 [1,5,8,0,7,0,4,0,2,10,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step61395 : Forces 13 101 10 [1,5,8,0,7,0,4,0,2,0,9,3] [] Required := by
  refine splitGap ?_ step114113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114114⟩, True.intro⟩, step114115⟩, True.intro⟩, step114116⟩, True.intro⟩, step114117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28810 : Forces 13 101 9 [1,5,8,0,7,0,4,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step61390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61391⟩, True.intro⟩, step61392⟩, True.intro⟩, step61393⟩, True.intro⟩, step61394⟩, step61395⟩, True.intro⟩
  decide +kernel

theorem step28811 : Forces 13 101 9 [1,5,0,8,7,0,4,0,2,0,0,3] [] Required := by
  refine priced 10001 [(106,p 0x659314932620e54931441883c618830c2),(320,p 0x659314932520e4c831439882c518828c2),(319,p 0x65931492a520e4c731439882c518828c2),(319,p 0x65931492a4a0e4c731439882c518828c2),(319,p 0x1954a524318c)] ?_
  decide +kernel

theorem step61396 : Forces 13 101 10 [1,5,0,0,7,8,4,0,2,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step61397 : Forces 13 101 10 [1,5,9,0,7,8,4,0,2,0,0,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step61398 : Forces 13 101 10 [1,5,0,9,7,8,4,0,2,0,0,3] [] Required := by
  refine priced 10001 [(435,p 0x1964c524c9483894184a0a34618828c2),(217,p 0xcb2629254941c4a0c2c518820c2),(218,p 0xcb2629254941c4a0c24418820c2),(434,p 0x6593149264a0e24418818c2),(1305,p 0x5ad6)] ?_
  decide +kernel

theorem step61399 : Forces 13 101 10 [1,5,0,0,7,8,4,9,2,0,0,3] [] Required := by
  refine collision 4 6 6 9 15 ?_
  decide +kernel

theorem step61400 : Forces 13 101 10 [1,5,0,0,7,8,4,0,2,9,0,3] [] Required := by
  refine priced 50 [(3,p 0x19316a18b495290712830f2c418820c2),(2,p 0x19316a18b495250712830f2c418820c2),(3,p 0xc98b50c5a4992838b24318818c2),(1,p 0x18b5891c318818c2)] ?_
  decide +kernel

theorem step61401 : Forces 13 101 10 [1,5,0,0,7,8,4,0,2,0,9,3] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step28812 : Forces 13 101 9 [1,5,0,0,7,8,4,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step61396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61397⟩, step61398⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61399⟩, True.intro⟩, step61400⟩, step61401⟩, True.intro⟩
  decide +kernel

theorem step28813 : Forces 13 101 9 [1,5,0,0,7,0,4,8,2,0,0,3] [] Required := by
  refine priced 10 [(1,p 0x659314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step28814 : Forces 13 101 9 [1,5,0,0,7,0,4,0,2,8,0,3] [] Required := by
  refine priced 10003 [(556,p 0x64c5a862d254a41c98e628f2c518828c2),(185,p 0x64c5a862d254941c78e628d24418820c2),(370,p 0x64c5a862d254941c78e628d24418818c2),(185,p 0x64c5a862d254941c78e628b24418818c2),(371,p 0x64c5a862d254941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step61402 : Forces 13 101 10 [1,5,0,0,7,0,4,0,2,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step114118 : Forces 13 101 11 [1,5,9,0,7,0,4,0,2,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step114119 : Forces 13 101 11 [1,5,9,10,7,0,4,0,2,0,8,3] [] Required := by
  refine priced 10000 [(630,p 0x32629264a41c99262873103186),(236,p 0x1931492a4a0e3c73143988),(79,p 0x193149264a0e3c73143988),(236,p 0x193149264a0e3c73143188)] ?_
  decide +kernel

theorem step114120 : Forces 13 101 11 [1,5,9,0,7,10,4,0,2,0,8,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step114121 : Forces 13 101 11 [1,5,9,0,7,0,4,10,2,0,8,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step114122 : Forces 13 101 11 [1,5,9,0,7,0,4,0,2,10,8,3] [] Required := by
  refine priced 5 [(1,p 0xa92838f1cc5162906),(1,p 0x63182108)] ?_
  decide +kernel

theorem step61403 : Forces 13 101 10 [1,5,9,0,7,0,4,0,2,0,8,3] [] Required := by
  refine splitGap ?_ step114118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114119⟩, True.intro⟩, step114120⟩, True.intro⟩, step114121⟩, True.intro⟩, step114122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61404 : Forces 13 101 10 [1,5,0,9,7,0,4,0,2,0,8,3] [] Required := by
  refine priced 16 [(1,p 0x1931492a520e4c731439882c518828c2),(1,p 0x1931492a520e4c731439882c418820c2)] ?_
  decide +kernel

theorem step114123 : Forces 13 101 11 [1,5,0,0,7,9,4,0,2,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step114124 : Forces 13 101 11 [1,5,10,0,7,9,4,0,2,0,8,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step114125 : Forces 13 101 11 [1,5,0,10,7,9,4,0,2,0,8,3] [] Required := by
  refine priced 9997 [(171,p 0xc98a499310718830a4144a083c718838c2),(85,p 0xc98a49931071483094144a083c718838c2),(1026,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step114126 : Forces 13 101 11 [1,5,0,0,7,9,4,10,2,0,8,3] [] Required := by
  refine collision 4 6 6 9 16 ?_
  decide +kernel

theorem step114127 : Forces 13 101 11 [1,5,0,0,7,9,4,0,2,10,8,3] [] Required := by
  refine collision 4 7 8 11 20 ?_
  decide +kernel

theorem step61405 : Forces 13 101 10 [1,5,0,0,7,9,4,0,2,0,8,3] [] Required := by
  refine splitGap ?_ step114123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114124⟩, step114125⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114126⟩, True.intro⟩, step114127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61406 : Forces 13 101 10 [1,5,0,0,7,0,4,9,2,0,8,3] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step61407 : Forces 13 101 10 [1,5,0,0,7,0,4,0,2,9,8,3] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step28815 : Forces 13 101 9 [1,5,0,0,7,0,4,0,2,0,8,3] [] Required := by
  refine splitGap ?_ step61402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61403⟩, step61404⟩, True.intro⟩, step61405⟩, True.intro⟩, step61406⟩, True.intro⟩, step61407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13234 : Forces 13 101 8 [1,5,0,0,7,0,4,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step28809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28810⟩, step28811⟩, True.intro⟩, step28812⟩, True.intro⟩, step28813⟩, True.intro⟩, step28814⟩, step28815⟩, True.intro⟩
  decide +kernel

theorem step28816 : Forces 13 101 9 [1,5,0,0,0,7,4,0,2,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step61408 : Forces 13 101 10 [1,5,8,0,0,7,4,0,2,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062278a41852082902),(1,p 0x6593149264a0e21061e68841842082102),(1,p 0xc98a51321071a2908)] ?_
  decide +kernel

theorem step61409 : Forces 13 101 10 [1,5,8,9,0,7,4,0,2,0,0,3] [] Required := by
  refine priced 10000 [(217,p 0x32c98a49529071283131ca40c51852882942),(218,p 0x6593149264a0e25061e3148),(1087,p 0x6593149264a0e21061e3148),(217,p 0x6552949264a0e21061e2948)] ?_
  decide +kernel

theorem step61410 : Forces 13 101 10 [1,5,8,0,9,7,4,0,2,0,0,3] [] Required := by
  refine priced 10001 [(417,p 0x32c98a499310716830a41478e41872083902),(208,p 0x32c98a4992d0714830941478e41872083902),(625,p 0xcaa5292)] ?_
  decide +kernel

theorem step61411 : Forces 13 101 10 [1,5,8,0,0,7,4,9,2,0,0,3] [] Required := by
  refine collision 5 7 7 9 11 ?_
  decide +kernel

theorem step61412 : Forces 13 101 10 [1,5,8,0,0,7,4,0,2,9,0,3] [] Required := by
  refine collision 5 7 8 10 11 ?_
  decide +kernel

theorem step114128 : Forces 13 101 11 [1,5,8,0,0,7,4,0,2,0,9,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step114129 : Forces 13 101 11 [1,5,8,10,0,7,4,0,2,0,9,3] [] Required := by
  refine priced 10002 [(278,p 0xc98a497250712830f1ca40c51862883142),(1111,p 0x32629254941c4a0c3c62902946)] ?_
  decide +kernel

theorem step434185 : Forces 13 101 16 [1,5,8,0,10,7,4,0,2,0,9,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step434186 : Forces 13 101 16 [1,5,8,15,10,7,4,0,2,0,9,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step434187 : Forces 13 101 16 [1,5,8,0,10,7,4,15,2,0,9,3] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step434188 : Forces 13 101 16 [1,5,8,0,10,7,4,0,2,15,9,3] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step408848 : Forces 13 101 15 [1,5,8,0,10,7,4,0,2,0,9,3] [] Required := by
  refine splitGap ?_ step434185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434186⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434187⟩, True.intro⟩, step434188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358703 : Forces 13 101 14 [1,5,8,0,10,7,4,0,2,0,9,3] [] Required := by
  refine advance 0 3 ?_ step408848
  decide +kernel

theorem step269833 : Forces 13 101 13 [1,5,8,0,10,7,4,0,2,0,9,3] [] Required := by
  refine advance 1 3 ?_ step358703
  decide +kernel

theorem step182099 : Forces 13 101 12 [1,5,8,0,10,7,4,0,2,0,9,3] [] Required := by
  refine advance 10 12 ?_ step269833
  decide +kernel

theorem step114130 : Forces 13 101 11 [1,5,8,0,10,7,4,0,2,0,9,3] [] Required := by
  refine advance 5 7 ?_ step182099
  decide +kernel

theorem step114131 : Forces 13 101 11 [1,5,8,0,0,7,4,10,2,0,9,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step114132 : Forces 13 101 11 [1,5,8,0,0,7,4,0,2,10,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step61413 : Forces 13 101 10 [1,5,8,0,0,7,4,0,2,0,9,3] [] Required := by
  refine splitGap ?_ step114128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114129⟩, step114130⟩, True.intro⟩, True.intro⟩, step114131⟩, True.intro⟩, step114132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28817 : Forces 13 101 9 [1,5,8,0,0,7,4,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step61408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61409⟩, step61410⟩, True.intro⟩, True.intro⟩, step61411⟩, True.intro⟩, step61412⟩, step61413⟩, True.intro⟩
  decide +kernel

theorem step28818 : Forces 13 101 9 [1,5,0,8,0,7,4,0,2,0,0,3] [] Required := by
  refine priced 7 [(1,p 0x65931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step61414 : Forces 13 101 10 [1,5,0,0,8,7,4,0,2,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step61415 : Forces 13 101 10 [1,5,9,0,8,7,4,0,2,0,0,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step61416 : Forces 13 101 10 [1,5,0,9,8,7,4,0,2,0,0,3] [] Required := by
  refine priced 10001 [(435,p 0x1964c524c9483894184a0a34618828c2),(217,p 0xcb2629254941c4a0c2c518820c2),(218,p 0xcb2629254941c4a0c24418820c2),(434,p 0x6593149264a0e24418818c2),(1305,p 0x5ad6)] ?_
  decide +kernel

theorem step61417 : Forces 13 101 10 [1,5,0,0,8,7,4,9,2,0,0,3] [] Required := by
  refine collision 5 7 7 9 11 ?_
  decide +kernel

theorem step61418 : Forces 13 101 10 [1,5,0,0,8,7,4,0,2,9,0,3] [] Required := by
  refine collision 5 7 8 10 11 ?_
  decide +kernel

theorem step114133 : Forces 13 101 11 [1,5,0,0,8,7,4,0,2,0,9,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step114134 : Forces 13 101 11 [1,5,10,0,8,7,4,0,2,0,9,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step114135 : Forces 13 101 11 [1,5,0,10,8,7,4,0,2,0,9,3] [] Required := by
  refine priced 9997 [(171,p 0xc98a499310718830a4144a083c718838c2),(85,p 0xc98a49931071483094144a083c718838c2),(1026,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step114136 : Forces 13 101 11 [1,5,0,0,8,7,4,10,2,0,9,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step114137 : Forces 13 101 11 [1,5,0,0,8,7,4,0,2,10,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step61419 : Forces 13 101 10 [1,5,0,0,8,7,4,0,2,0,9,3] [] Required := by
  refine splitGap ?_ step114133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114134⟩, step114135⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114136⟩, True.intro⟩, step114137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28819 : Forces 13 101 9 [1,5,0,0,8,7,4,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step61414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61415⟩, step61416⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61417⟩, True.intro⟩, step61418⟩, step61419⟩, True.intro⟩
  decide +kernel

theorem step28820 : Forces 13 101 9 [1,5,0,0,0,7,4,8,2,0,0,3] [] Required := by
  refine priced 10002 [(441,p 0x1964c52462904cf34618820c2),(147,p 0x1964c52462903cd24418820c2),(687,p 0xcb262923cd24418820c2),(49,p 0xcb262923cd1c318818c2),(147,p 0x1954a524314a1c318818c2)] ?_
  decide +kernel

theorem step28821 : Forces 13 101 9 [1,5,0,0,0,7,4,0,2,8,0,3] [] Required := by
  refine priced 10002 [(833,p 0x64c5a862d254941c4a0c3cd24418820c2),(834,p 0x3262d431692a4a0e3cd24418820c2)] ?_
  decide +kernel

theorem step28822 : Forces 13 101 9 [1,5,0,0,0,7,4,0,2,0,8,3] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step13235 : Forces 13 101 8 [1,5,0,0,0,7,4,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step28816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28817⟩, step28818⟩, step28819⟩, True.intro⟩, True.intro⟩, step28820⟩, True.intro⟩, step28821⟩, step28822⟩, True.intro⟩
  decide +kernel

theorem step13236 : Forces 13 101 8 [1,5,0,0,0,0,4,7,2,0,0,3] [] Required := by
  refine priced 10003 [(194,p 0xcb26292314818a3954d13c518828c2),(583,p 0xcb26292314818a3934cf2c518828c2),(485,p 0xc94a5112c91c318818c2),(388,p 0x62d62c91c318818c2)] ?_
  decide +kernel

theorem step13237 : Forces 13 101 8 [1,5,0,0,0,0,4,0,2,7,0,3] [] Required := by
  refine priced 10002 [(417,p 0xc98b50c5a4a9483933cf2c518828c2),(139,p 0xc98b50c5a4a9483933cf2c418820c2),(277,p 0xc98b50c5a4a9483913cd2c418820c2),(278,p 0xc98b50c5a499283913cd24418820c2),(556,p 0xc98b50c5a4992838f3cb1c318818c2)] ?_
  decide +kernel

theorem step28823 : Forces 13 101 9 [1,5,0,0,0,0,4,0,2,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step61420 : Forces 13 101 10 [1,5,8,0,0,0,4,0,2,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step61421 : Forces 13 101 10 [1,5,8,9,0,0,4,0,2,0,7,3] [] Required := by
  refine priced 10001 [(909,p 0x1931492a4a0e4cf18a40a51852882942),(455,p 0x3262924c941c79a2948),(454,p 0x2a52924c941c79a2948)] ?_
  decide +kernel

theorem step182100 : Forces 13 101 12 [1,5,8,0,9,0,4,0,2,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step182101 : Forces 13 101 12 [1,5,8,11,9,0,4,0,2,0,7,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step269834 : Forces 13 101 13 [1,5,8,0,9,11,4,0,2,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269835 : Forces 13 101 13 [1,5,8,12,9,11,4,0,2,0,7,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step269836 : Forces 13 101 13 [1,5,8,0,9,11,4,12,2,0,7,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step269837 : Forces 13 101 13 [1,5,8,0,9,11,4,0,2,12,7,3] [] Required := by
  refine collision 4 7 8 12 24 ?_
  decide +kernel

theorem step182102 : Forces 13 101 12 [1,5,8,0,9,11,4,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step269834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269835⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269836⟩, True.intro⟩, step269837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182103 : Forces 13 101 12 [1,5,8,0,9,0,4,11,2,0,7,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step182104 : Forces 13 101 12 [1,5,8,0,9,0,4,0,2,11,7,3] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step114138 : Forces 13 101 11 [1,5,8,0,9,0,4,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step182100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182101⟩, True.intro⟩, step182102⟩, True.intro⟩, step182103⟩, True.intro⟩, step182104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61422 : Forces 13 101 10 [1,5,8,0,9,0,4,0,2,0,7,3] [] Required := by
  refine advance 10 12 ?_ step114138
  decide +kernel

theorem step61423 : Forces 13 101 10 [1,5,8,0,0,9,4,0,2,0,7,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step61424 : Forces 13 101 10 [1,5,8,0,0,0,4,9,2,0,7,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step61425 : Forces 13 101 10 [1,5,8,0,0,0,4,0,2,9,7,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c89e58a41842082102),(1,p 0x132507227962906)] ?_
  decide +kernel

theorem step28824 : Forces 13 101 9 [1,5,8,0,0,0,4,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step61420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61421⟩, step61422⟩, step61423⟩, True.intro⟩, step61424⟩, True.intro⟩, step61425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28825 : Forces 13 101 9 [1,5,0,8,0,0,4,0,2,0,7,3] [] Required := by
  refine priced 10001 [(313,p 0x3262925ca41c99e39482c518828c2),(312,p 0x32629254a41c99e39482c518828c2),(313,p 0x32629254a41c99e39482c418820c2),(312,p 0x32629254941c99e39482c418820c2)] ?_
  decide +kernel

theorem step61426 : Forces 13 101 10 [1,5,0,0,8,0,4,0,2,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step182105 : Forces 13 101 12 [1,5,9,0,8,0,4,0,2,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step182106 : Forces 13 101 12 [1,5,9,11,8,0,4,0,2,0,7,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step182107 : Forces 13 101 12 [1,5,9,0,8,11,4,0,2,0,7,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step182108 : Forces 13 101 12 [1,5,9,0,8,0,4,11,2,0,7,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step182109 : Forces 13 101 12 [1,5,9,0,8,0,4,0,2,11,7,3] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a2c420c2104)] ?_
  decide +kernel

theorem step114139 : Forces 13 101 11 [1,5,9,0,8,0,4,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step182105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182106⟩, True.intro⟩, step182107⟩, True.intro⟩, step182108⟩, True.intro⟩, step182109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61427 : Forces 13 101 10 [1,5,9,0,8,0,4,0,2,0,7,3] [] Required := by
  refine advance 10 12 ?_ step114139
  decide +kernel

theorem step182110 : Forces 13 101 12 [1,5,0,9,8,0,4,0,2,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step182111 : Forces 13 101 12 [1,5,11,9,8,0,4,0,2,0,7,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step182112 : Forces 13 101 12 [1,5,0,9,8,11,4,0,2,0,7,3] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step182113 : Forces 13 101 12 [1,5,0,9,8,0,4,11,2,0,7,3] [] Required := by
  refine collision 3 5 6 9 17 ?_
  decide +kernel

theorem step182114 : Forces 13 101 12 [1,5,0,9,8,0,4,0,2,11,7,3] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a24318818c2)] ?_
  decide +kernel

theorem step114140 : Forces 13 101 11 [1,5,0,9,8,0,4,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step182110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182111⟩, True.intro⟩, True.intro⟩, step182112⟩, True.intro⟩, step182113⟩, True.intro⟩, step182114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61428 : Forces 13 101 10 [1,5,0,9,8,0,4,0,2,0,7,3] [] Required := by
  refine advance 10 12 ?_ step114140
  decide +kernel

theorem step182115 : Forces 13 101 12 [1,5,0,0,8,9,4,0,2,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step182116 : Forces 13 101 12 [1,5,11,0,8,9,4,0,2,0,7,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step182117 : Forces 13 101 12 [1,5,0,11,8,9,4,0,2,0,7,3] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step182118 : Forces 13 101 12 [1,5,0,0,8,9,4,11,2,0,7,3] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step182119 : Forces 13 101 12 [1,5,0,0,8,9,4,0,2,11,7,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step114141 : Forces 13 101 11 [1,5,0,0,8,9,4,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step182115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182116⟩, step182117⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182118⟩, True.intro⟩, step182119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61429 : Forces 13 101 10 [1,5,0,0,8,9,4,0,2,0,7,3] [] Required := by
  refine advance 10 12 ?_ step114141
  decide +kernel

theorem step61430 : Forces 13 101 10 [1,5,0,0,8,0,4,9,2,0,7,3] [] Required := by
  refine priced 10000 [(455,p 0x19314918a40c51c992628d2c518828c2),(454,p 0x19314918a40a51c98e628d2c418820c2),(2727,p 0x18c61218c6)] ?_
  decide +kernel

theorem step61431 : Forces 13 101 10 [1,5,0,0,8,0,4,0,2,9,7,3] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step28826 : Forces 13 101 9 [1,5,0,0,8,0,4,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step61426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61427⟩, step61428⟩, True.intro⟩, step61429⟩, True.intro⟩, step61430⟩, True.intro⟩, step61431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61432 : Forces 13 101 10 [1,5,0,0,0,8,4,0,2,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step182120 : Forces 13 101 12 [1,5,9,0,0,8,4,0,2,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step182121 : Forces 13 101 12 [1,5,9,11,0,8,4,0,2,0,7,3] [] Required := by
  refine priced 10002 [(1111,p 0x3262924c941c4a0c3c72902946),(556,p 0x193149264a0e25061e2948)] ?_
  decide +kernel

theorem step358704 : Forces 13 101 14 [1,5,9,0,11,8,4,0,2,0,7,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step358705 : Forces 13 101 14 [1,5,9,13,11,8,4,0,2,0,7,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step358706 : Forces 13 101 14 [1,5,9,0,11,8,4,13,2,0,7,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step358707 : Forces 13 101 14 [1,5,9,0,11,8,4,0,2,13,7,3] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step269838 : Forces 13 101 13 [1,5,9,0,11,8,4,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step358704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358705⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358706⟩, True.intro⟩, step358707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182122 : Forces 13 101 12 [1,5,9,0,11,8,4,0,2,0,7,3] [] Required := by
  refine advance 5 7 ?_ step269838
  decide +kernel

theorem step182123 : Forces 13 101 12 [1,5,9,0,0,8,4,11,2,0,7,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step182124 : Forces 13 101 12 [1,5,9,0,0,8,4,0,2,11,7,3] [] Required := by
  refine priced 5 [(1,p 0x264a0e21061e58841842082102),(1,p 0x294a)] ?_
  decide +kernel

theorem step114142 : Forces 13 101 11 [1,5,9,0,0,8,4,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step182120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182121⟩, step182122⟩, True.intro⟩, True.intro⟩, step182123⟩, True.intro⟩, step182124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61433 : Forces 13 101 10 [1,5,9,0,0,8,4,0,2,0,7,3] [] Required := by
  refine advance 10 12 ?_ step114142
  decide +kernel

theorem step61434 : Forces 13 101 10 [1,5,0,9,0,8,4,0,2,0,7,3] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e39482c418820c2),(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step182125 : Forces 13 101 12 [1,5,0,0,9,8,4,0,2,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step182126 : Forces 13 101 12 [1,5,11,0,9,8,4,0,2,0,7,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step182127 : Forces 13 101 12 [1,5,0,11,9,8,4,0,2,0,7,3] [] Required := by
  refine priced 13 [(1,p 0x32629254941c4a0c2c418820c2),(1,p 0x3262924c941c4a0c24418820c2)] ?_
  decide +kernel

theorem step182128 : Forces 13 101 12 [1,5,0,0,9,8,4,11,2,0,7,3] [] Required := by
  refine collision 4 6 6 9 17 ?_
  decide +kernel

theorem step182129 : Forces 13 101 12 [1,5,0,0,9,8,4,0,2,11,7,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step114143 : Forces 13 101 11 [1,5,0,0,9,8,4,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step182125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182126⟩, step182127⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182128⟩, True.intro⟩, step182129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61435 : Forces 13 101 10 [1,5,0,0,9,8,4,0,2,0,7,3] [] Required := by
  refine advance 10 12 ?_ step114143
  decide +kernel

theorem step61436 : Forces 13 101 10 [1,5,0,0,0,8,4,9,2,0,7,3] [] Required := by
  refine priced 9999 [(177,p 0x19314918a40c51c5a8c4d33c618830c2),(354,p 0x64c52452904cd24418820c2),(796,p 0x3262923cd24418820c2),(266,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step61437 : Forces 13 101 10 [1,5,0,0,0,8,4,0,2,9,7,3] [] Required := by
  refine priced 3 [(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step28827 : Forces 13 101 9 [1,5,0,0,0,8,4,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step61432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61433⟩, step61434⟩, step61435⟩, True.intro⟩, True.intro⟩, step61436⟩, True.intro⟩, step61437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28828 : Forces 13 101 9 [1,5,0,0,0,0,4,8,2,0,7,3] [] Required := by
  refine collision 7 9 10 12 10 ?_
  decide +kernel

theorem step28829 : Forces 13 101 9 [1,5,0,0,0,0,4,0,2,8,7,3] [] Required := by
  refine collision 8 10 10 12 10 ?_
  decide +kernel

theorem step13238 : Forces 13 101 8 [1,5,0,0,0,0,4,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step28823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28824⟩, step28825⟩, step28826⟩, step28827⟩, True.intro⟩, step28828⟩, True.intro⟩, step28829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6183 : Forces 13 101 7 [1,5,0,0,0,0,4,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step13231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13232⟩, step13233⟩, step13234⟩, step13235⟩, True.intro⟩, step13236⟩, True.intro⟩, step13237⟩, step13238⟩, True.intro⟩
  decide +kernel

theorem step2385 : Forces 13 101 6 [1,5,0,0,0,0,4,0,2,0,0,3] [] Required := by
  refine advance 0 2 ?_ step6183
  decide +kernel

end Pure13L101
