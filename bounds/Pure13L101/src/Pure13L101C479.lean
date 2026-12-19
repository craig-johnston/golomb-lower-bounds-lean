import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13162 : Forces 13 101 8 [1,5,0,0,4,0,0,0,2,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca6990628f2c518828c2),(1,p 0x1964c5249a688e628d24418820c2),(1,p 0x64c5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step28734 : Forces 13 101 9 [1,5,7,0,4,0,0,0,2,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb262926534c831478a41852082902),(1,p 0xcb262924d344731468841842082102),(1,p 0x3262944d13c63142908)] ?_
  decide +kernel

theorem step28735 : Forces 13 101 9 [1,5,7,8,4,0,0,0,2,0,0,3] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step28736 : Forces 13 101 9 [1,5,7,0,4,8,0,0,2,0,0,3] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step61272 : Forces 13 101 10 [1,5,7,0,4,0,8,0,2,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step61273 : Forces 13 101 10 [1,5,7,9,4,0,8,0,2,0,0,3] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step61274 : Forces 13 101 10 [1,5,7,0,4,9,8,0,2,0,0,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step61275 : Forces 13 101 10 [1,5,7,0,4,0,8,9,2,0,0,3] [] Required := by
  refine priced 9 [(1,p 0x32c98a48b520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step61276 : Forces 13 101 10 [1,5,7,0,4,0,8,0,2,9,0,3] [] Required := by
  refine priced 10002 [(952,p 0x3262d431692a520e4c731468a41852082902),(477,p 0xc98b50c5a4a92838f1cc5162106),(1428,p 0xb5ac318c)] ?_
  decide +kernel

theorem step61277 : Forces 13 101 10 [1,5,7,0,4,0,8,0,2,0,9,3] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step28737 : Forces 13 101 9 [1,5,7,0,4,0,8,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step61272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61273⟩, True.intro⟩, step61274⟩, True.intro⟩, step61275⟩, True.intro⟩, step61276⟩, step61277⟩, True.intro⟩
  decide +kernel

theorem step28738 : Forces 13 101 9 [1,5,7,0,4,0,0,8,2,0,0,3] [] Required := by
  refine priced 20 [(2,p 0x659314918a4154c831468c41852082902),(1,p 0xc5ac89a318a)] ?_
  decide +kernel

theorem step28739 : Forces 13 101 9 [1,5,7,0,4,0,0,0,2,8,0,3] [] Required := by
  refine priced 10000 [(313,p 0x64c5a862d25d54c731468c41852082902),(156,p 0x64c5a862d25554c731468c41852082902),(312,p 0x64c5a862d25533c731468a41852082902),(625,p 0x19316a18b4954cf1cc5162106),(625,p 0x62d64cf3c63142108),(313,p 0x1e318c)] ?_
  decide +kernel

theorem step61278 : Forces 13 101 10 [1,5,7,0,4,0,0,0,2,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step61279 : Forces 13 101 10 [1,5,7,9,4,0,0,0,2,0,8,3] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step61280 : Forces 13 101 10 [1,5,7,0,4,9,0,0,2,0,8,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step114007 : Forces 13 101 11 [1,5,7,0,4,0,9,0,2,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step114008 : Forces 13 101 11 [1,5,7,10,4,0,9,0,2,0,8,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step434168 : Forces 13 101 16 [1,5,7,0,4,10,9,0,2,0,8,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step434169 : Forces 13 101 16 [1,5,7,15,4,10,9,0,2,0,8,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step445178 : Forces 13 101 17 [1,5,7,0,4,10,9,15,2,0,8,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445179 : Forces 13 101 17 [1,5,7,16,4,10,9,15,2,0,8,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step445180 : Forces 13 101 17 [1,5,7,0,4,10,9,15,2,16,8,3] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step434170 : Forces 13 101 16 [1,5,7,0,4,10,9,15,2,0,8,3] [] Required := by
  refine splitGap ?_ step445178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434171 : Forces 13 101 16 [1,5,7,0,4,10,9,0,2,15,8,3] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step408828 : Forces 13 101 15 [1,5,7,0,4,10,9,0,2,0,8,3] [] Required := by
  refine splitGap ?_ step434168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434169⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434170⟩, True.intro⟩, step434171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358691 : Forces 13 101 14 [1,5,7,0,4,10,9,0,2,0,8,3] [] Required := by
  refine advance 4 6 ?_ step408828
  decide +kernel

theorem step269723 : Forces 13 101 13 [1,5,7,0,4,10,9,0,2,0,8,3] [] Required := by
  refine advance 0 3 ?_ step358691
  decide +kernel

theorem step181930 : Forces 13 101 12 [1,5,7,0,4,10,9,0,2,0,8,3] [] Required := by
  refine advance 1 3 ?_ step269723
  decide +kernel

theorem step114009 : Forces 13 101 11 [1,5,7,0,4,10,9,0,2,0,8,3] [] Required := by
  refine advance 10 12 ?_ step181930
  decide +kernel

theorem step114010 : Forces 13 101 11 [1,5,7,0,4,0,9,10,2,0,8,3] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step114011 : Forces 13 101 11 [1,5,7,0,4,0,9,0,2,10,8,3] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step61281 : Forces 13 101 10 [1,5,7,0,4,0,9,0,2,0,8,3] [] Required := by
  refine splitGap ?_ step114007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114008⟩, True.intro⟩, step114009⟩, True.intro⟩, step114010⟩, True.intro⟩, step114011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61282 : Forces 13 101 10 [1,5,7,0,4,0,0,9,2,0,8,3] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step61283 : Forces 13 101 10 [1,5,7,0,4,0,0,0,2,9,8,3] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step28740 : Forces 13 101 9 [1,5,7,0,4,0,0,0,2,0,8,3] [] Required := by
  refine splitGap ?_ step61278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61279⟩, True.intro⟩, step61280⟩, step61281⟩, step61282⟩, True.intro⟩, step61283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13163 : Forces 13 101 8 [1,5,7,0,4,0,0,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step28734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28735⟩, True.intro⟩, step28736⟩, step28737⟩, step28738⟩, True.intro⟩, step28739⟩, step28740⟩, True.intro⟩
  decide +kernel

theorem step13164 : Forces 13 101 8 [1,5,0,7,4,0,0,0,2,0,0,3] [] Required := by
  refine priced 10000 [(270,p 0xcb262926554c9314398834618830c2),(541,p 0xcb262926554c731439882c518828c2),(270,p 0xcb262925533c731439882c418820c2),(541,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step28741 : Forces 13 101 9 [1,5,0,0,4,7,0,0,2,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f2c518828c2),(1,p 0xcb262924d320e60e728d24418820c2),(1,p 0x19314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step28742 : Forces 13 101 9 [1,5,8,0,4,7,0,0,2,0,0,3] [] Required := by
  refine priced 9998 [(714,p 0x659314932a92730939478c41862083102),(715,p 0x32a94a4933c73982108),(714,p 0x1954a52439ce)] ?_
  decide +kernel

theorem step28743 : Forces 13 101 9 [1,5,0,8,4,7,0,0,2,0,0,3] [] Required := by
  refine priced 9998 [(833,p 0x659314932a92730939439c834618830c2),(834,p 0x1954a52439ce)] ?_
  decide +kernel

theorem step28744 : Forces 13 101 9 [1,5,0,0,4,7,8,0,2,0,0,3] [] Required := by
  refine priced 9998 [(649,p 0x6593149325a0e290612828f3c618830c2),(390,p 0x6592d4912840b1c318818c2),(130,p 0x65529491084091c318818c2)] ?_
  decide +kernel

theorem step28745 : Forces 13 101 9 [1,5,0,0,4,7,0,8,2,0,0,3] [] Required := by
  refine priced 10000 [(318,p 0x659314918a41528e612729134618830c2),(186,p 0x659314918a41528e612728d34518828c2),(239,p 0x659314918a41524e610728d34518828c2),(185,p 0x659314918a41524e610728d2c418820c2),(213,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step28746 : Forces 13 101 9 [1,5,0,0,4,7,0,0,2,8,0,3] [] Required := by
  refine priced 9999 [(103,p 0x64c5a862d265928e614728f34618830c2),(464,p 0x64c5a862d265528e612728f34618830c2),(309,p 0x64c5a862d254f1ce60e728d24318818c2),(258,p 0x64c5a862d254f1ce60e728b24318818c2),(309,p 0x64c5a862d24cf1ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step28747 : Forces 13 101 9 [1,5,0,0,4,7,0,0,2,0,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step13165 : Forces 13 101 8 [1,5,0,0,4,7,0,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step28741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28742⟩, step28743⟩, True.intro⟩, True.intro⟩, step28744⟩, step28745⟩, True.intro⟩, step28746⟩, step28747⟩, True.intro⟩
  decide +kernel

theorem step28748 : Forces 13 101 9 [1,5,0,0,4,0,7,0,2,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step61284 : Forces 13 101 10 [1,5,8,0,4,0,7,0,2,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step61285 : Forces 13 101 10 [1,5,8,9,4,0,7,0,2,0,0,3] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step61286 : Forces 13 101 10 [1,5,8,0,4,9,7,0,2,0,0,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step61287 : Forces 13 101 10 [1,5,8,0,4,0,7,9,2,0,0,3] [] Required := by
  refine priced 9 [(1,p 0x32c98a48b520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step61288 : Forces 13 101 10 [1,5,8,0,4,0,7,0,2,9,0,3] [] Required := by
  refine priced 10002 [(952,p 0x3262d431692a520e4c731468a41852082902),(477,p 0xc98b50c5a4a92838f1cc5162106),(1428,p 0xb5ac318c)] ?_
  decide +kernel

theorem step114012 : Forces 13 101 11 [1,5,8,0,4,0,7,0,2,0,9,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step114013 : Forces 13 101 11 [1,5,8,10,4,0,7,0,2,0,9,3] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step114014 : Forces 13 101 11 [1,5,8,0,4,10,7,0,2,0,9,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step114015 : Forces 13 101 11 [1,5,8,0,4,0,7,10,2,0,9,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step114016 : Forces 13 101 11 [1,5,8,0,4,0,7,0,2,10,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step61289 : Forces 13 101 10 [1,5,8,0,4,0,7,0,2,0,9,3] [] Required := by
  refine splitGap ?_ step114012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114013⟩, True.intro⟩, step114014⟩, True.intro⟩, step114015⟩, True.intro⟩, step114016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28749 : Forces 13 101 9 [1,5,8,0,4,0,7,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step61284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61285⟩, True.intro⟩, step61286⟩, True.intro⟩, step61287⟩, True.intro⟩, step61288⟩, step61289⟩, True.intro⟩
  decide +kernel

theorem step28750 : Forces 13 101 9 [1,5,0,8,4,0,7,0,2,0,0,3] [] Required := by
  refine priced 10001 [(106,p 0x659314932620e54931441883c618830c2),(320,p 0x659314932520e4c831439882c518828c2),(319,p 0x65931492a520e4c731439882c518828c2),(319,p 0x65931492a4a0e4c731439882c518828c2),(319,p 0x1954a524318c)] ?_
  decide +kernel

theorem step61290 : Forces 13 101 10 [1,5,0,0,4,8,7,0,2,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step61291 : Forces 13 101 10 [1,5,9,0,4,8,7,0,2,0,0,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step61292 : Forces 13 101 10 [1,5,0,9,4,8,7,0,2,0,0,3] [] Required := by
  refine priced 10002 [(247,p 0x1964c524c9883894184a0a34618830c2),(123,p 0x1964c524c9283894184a0a34618830c2),(247,p 0x1964c524c9283894184a0a34518828c2),(618,p 0x6593149264a0e2c318818c2)] ?_
  decide +kernel

theorem step61293 : Forces 13 101 10 [1,5,0,0,4,8,7,9,2,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x659314918a40f2c518828c2),(1,p 0x32c98a48d24418820c2),(1,p 0xc98a50b1c318818c2)] ?_
  decide +kernel

theorem step61294 : Forces 13 101 10 [1,5,0,0,4,8,7,0,2,9,0,3] [] Required := by
  refine priced 10002 [(588,p 0x3262d4316932520e290612828f34618830c2),(294,p 0xc98b50c5a4992838d24318818c2),(589,p 0x3262d4316912840b1c318818c2)] ?_
  decide +kernel

theorem step61295 : Forces 13 101 10 [1,5,0,0,4,8,7,0,2,0,9,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step28751 : Forces 13 101 9 [1,5,0,0,4,8,7,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step61290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61291⟩, step61292⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61293⟩, True.intro⟩, step61294⟩, step61295⟩, True.intro⟩
  decide +kernel

theorem step28752 : Forces 13 101 9 [1,5,0,0,4,0,7,8,2,0,0,3] [] Required := by
  refine priced 10 [(1,p 0x659314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step28753 : Forces 13 101 9 [1,5,0,0,4,0,7,0,2,8,0,3] [] Required := by
  refine priced 10003 [(556,p 0x64c5a862d254a41c98e628f2c518828c2),(185,p 0x64c5a862d254941c78e628d24418820c2),(370,p 0x64c5a862d254941c78e628d24418818c2),(185,p 0x64c5a862d254941c78e628b24418818c2),(371,p 0x64c5a862d254941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step61296 : Forces 13 101 10 [1,5,0,0,4,0,7,0,2,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step114017 : Forces 13 101 11 [1,5,9,0,4,0,7,0,2,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step114018 : Forces 13 101 11 [1,5,9,10,4,0,7,0,2,0,8,3] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step114019 : Forces 13 101 11 [1,5,9,0,4,10,7,0,2,0,8,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step114020 : Forces 13 101 11 [1,5,9,0,4,0,7,10,2,0,8,3] [] Required := by
  refine priced 21 [(1,p 0xc98a48c5205a8e4c931478c41852082902),(1,p 0xc98a48c520528e4c931478a41852082902)] ?_
  decide +kernel

theorem step114021 : Forces 13 101 11 [1,5,9,0,4,0,7,0,2,10,8,3] [] Required := by
  refine priced 9999 [(588,p 0x2a4a0e3c731468a41852082902),(2353,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step61297 : Forces 13 101 10 [1,5,9,0,4,0,7,0,2,0,8,3] [] Required := by
  refine splitGap ?_ step114017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114018⟩, True.intro⟩, step114019⟩, True.intro⟩, step114020⟩, True.intro⟩, step114021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61298 : Forces 13 101 10 [1,5,0,9,4,0,7,0,2,0,8,3] [] Required := by
  refine priced 17 [(1,p 0x19314932520e4c9314398834518828c2),(1,p 0x1931492a4a0e3c731439882c418820c2)] ?_
  decide +kernel

theorem step114022 : Forces 13 101 11 [1,5,0,0,4,9,7,0,2,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step114023 : Forces 13 101 11 [1,5,10,0,4,9,7,0,2,0,8,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step114024 : Forces 13 101 11 [1,5,0,10,4,9,7,0,2,0,8,3] [] Required := by
  refine priced 10001 [(435,p 0x64c524c9483894184a0a34618828c2),(217,p 0x32629254941c4a0c2c518820c2),(218,p 0x32629254941c4a0c24418820c2),(434,p 0x193149264a0e24418818c2)] ?_
  decide +kernel

theorem step114025 : Forces 13 101 11 [1,5,0,0,4,9,7,10,2,0,8,3] [] Required := by
  refine priced 21 [(1,p 0x326292314816a38f34518828c2),(1,p 0x326292314814a38f2c518828c2)] ?_
  decide +kernel

theorem step114026 : Forces 13 101 11 [1,5,0,0,4,9,7,0,2,10,8,3] [] Required := by
  refine collision 4 7 8 11 20 ?_
  decide +kernel

theorem step61299 : Forces 13 101 10 [1,5,0,0,4,9,7,0,2,0,8,3] [] Required := by
  refine splitGap ?_ step114022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114023⟩, step114024⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114025⟩, True.intro⟩, step114026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61300 : Forces 13 101 10 [1,5,0,0,4,0,7,9,2,0,8,3] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step61301 : Forces 13 101 10 [1,5,0,0,4,0,7,0,2,9,8,3] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step28754 : Forces 13 101 9 [1,5,0,0,4,0,7,0,2,0,8,3] [] Required := by
  refine splitGap ?_ step61296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61297⟩, step61298⟩, True.intro⟩, step61299⟩, True.intro⟩, step61300⟩, True.intro⟩, step61301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13166 : Forces 13 101 8 [1,5,0,0,4,0,7,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step28748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28749⟩, step28750⟩, True.intro⟩, step28751⟩, True.intro⟩, step28752⟩, True.intro⟩, step28753⟩, step28754⟩, True.intro⟩
  decide +kernel

theorem step13167 : Forces 13 101 8 [1,5,0,0,4,0,0,7,2,0,0,3] [] Required := by
  refine priced 10 [(1,p 0xcb2629231482a992628d34518828c2)] ?_
  decide +kernel

theorem step13168 : Forces 13 101 8 [1,5,0,0,4,0,0,0,2,7,0,3] [] Required := by
  refine priced 9998 [(103,p 0xc98b50c5a4caea92628f34618830c2),(103,p 0xc98b50c5a4caaa92628f34618830c2),(103,p 0xc98b50c5a4caaa92628f34518828c2),(516,p 0xc98b50c5a4aa678e628d2c418820c2),(412,p 0xc98b50c5a4aa678e628d24318818c2),(309,p 0xc98b50c5a4aa278e628b24318818c2)] ?_
  decide +kernel

theorem step28755 : Forces 13 101 9 [1,5,0,0,4,0,0,0,2,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step61302 : Forces 13 101 10 [1,5,8,0,4,0,0,0,2,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step61303 : Forces 13 101 10 [1,5,8,9,4,0,0,0,2,0,7,3] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step61304 : Forces 13 101 10 [1,5,8,0,4,9,0,0,2,0,7,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step181931 : Forces 13 101 12 [1,5,8,0,4,0,9,0,2,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step181932 : Forces 13 101 12 [1,5,8,11,4,0,9,0,2,0,7,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step269724 : Forces 13 101 13 [1,5,8,0,4,11,9,0,2,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269725 : Forces 13 101 13 [1,5,8,12,4,11,9,0,2,0,7,3] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step269726 : Forces 13 101 13 [1,5,8,0,4,11,9,12,2,0,7,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step269727 : Forces 13 101 13 [1,5,8,0,4,11,9,0,2,12,7,3] [] Required := by
  refine collision 4 7 8 12 24 ?_
  decide +kernel

theorem step181933 : Forces 13 101 12 [1,5,8,0,4,11,9,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step269724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269725⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269726⟩, True.intro⟩, step269727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181934 : Forces 13 101 12 [1,5,8,0,4,0,9,11,2,0,7,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step181935 : Forces 13 101 12 [1,5,8,0,4,0,9,0,2,11,7,3] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step114027 : Forces 13 101 11 [1,5,8,0,4,0,9,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step181931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181932⟩, True.intro⟩, step181933⟩, True.intro⟩, step181934⟩, True.intro⟩, step181935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61305 : Forces 13 101 10 [1,5,8,0,4,0,9,0,2,0,7,3] [] Required := by
  refine advance 10 12 ?_ step114027
  decide +kernel

theorem step61306 : Forces 13 101 10 [1,5,8,0,4,0,0,9,2,0,7,3] [] Required := by
  refine priced 10 [(1,p 0x19314918a4154c831468a41852082902),(1,p 0x3c63182108),(1,p 0x318c)] ?_
  decide +kernel

theorem step61307 : Forces 13 101 10 [1,5,8,0,4,0,0,0,2,9,7,3] [] Required := by
  refine priced 3 [(1,p 0x4d13c63142908)] ?_
  decide +kernel

theorem step28756 : Forces 13 101 9 [1,5,8,0,4,0,0,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step61302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61303⟩, True.intro⟩, step61304⟩, step61305⟩, step61306⟩, True.intro⟩, step61307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28757 : Forces 13 101 9 [1,5,0,8,4,0,0,0,2,0,7,3] [] Required := by
  refine priced 9997 [(816,p 0x3262926554c8314398834518828c2),(204,p 0x3262925533c731439882c518828c2),(204,p 0x54a52479a318a),(205,p 0x1e318c)] ?_
  decide +kernel

theorem step61308 : Forces 13 101 10 [1,5,0,0,4,8,0,0,2,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step181936 : Forces 13 101 12 [1,5,9,0,4,8,0,0,2,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step181937 : Forces 13 101 12 [1,5,9,11,4,8,0,0,2,0,7,3] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step358692 : Forces 13 101 14 [1,5,9,0,4,8,11,0,2,0,7,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step358693 : Forces 13 101 14 [1,5,9,13,4,8,11,0,2,0,7,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step358694 : Forces 13 101 14 [1,5,9,0,4,8,11,13,2,0,7,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step358695 : Forces 13 101 14 [1,5,9,0,4,8,11,0,2,13,7,3] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step269728 : Forces 13 101 13 [1,5,9,0,4,8,11,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step358692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358693⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358694⟩, True.intro⟩, step358695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181938 : Forces 13 101 12 [1,5,9,0,4,8,11,0,2,0,7,3] [] Required := by
  refine advance 4 6 ?_ step269728
  decide +kernel

theorem step181939 : Forces 13 101 12 [1,5,9,0,4,8,0,11,2,0,7,3] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939468c41852082902),(527,p 0xc98a48c520992730939468a41852082902)] ?_
  decide +kernel

theorem step181940 : Forces 13 101 12 [1,5,9,0,4,8,0,0,2,11,7,3] [] Required := by
  refine priced 10002 [(417,p 0x2a88e730739468c41852082902),(2500,p 0x134473982908),(416,p 0x133c73982908)] ?_
  decide +kernel

theorem step114028 : Forces 13 101 11 [1,5,9,0,4,8,0,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step181936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181937⟩, True.intro⟩, True.intro⟩, step181938⟩, step181939⟩, True.intro⟩, step181940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61309 : Forces 13 101 10 [1,5,9,0,4,8,0,0,2,0,7,3] [] Required := by
  refine advance 10 12 ?_ step114028
  decide +kernel

theorem step61310 : Forces 13 101 10 [1,5,0,9,4,8,0,0,2,0,7,3] [] Required := by
  refine priced 9998 [(833,p 0x19314932a92730939439c834618830c2),(834,p 0x54a52439ce)] ?_
  decide +kernel

theorem step181941 : Forces 13 101 12 [1,5,0,0,4,8,9,0,2,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step181942 : Forces 13 101 12 [1,5,11,0,4,8,9,0,2,0,7,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step181943 : Forces 13 101 12 [1,5,0,11,4,8,9,0,2,0,7,3] [] Required := by
  refine priced 9997 [(833,p 0x64c524c9483894184a0a34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step181944 : Forces 13 101 12 [1,5,0,0,4,8,9,11,2,0,7,3] [] Required := by
  refine priced 40 [(3,p 0x326292314814a38f34518828c2),(1,p 0x326292314814a38d2c418820c2),(3,p 0x18c6)] ?_
  decide +kernel

theorem step181945 : Forces 13 101 12 [1,5,0,0,4,8,9,0,2,11,7,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step114029 : Forces 13 101 11 [1,5,0,0,4,8,9,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step181941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181942⟩, step181943⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181944⟩, True.intro⟩, step181945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61311 : Forces 13 101 10 [1,5,0,0,4,8,9,0,2,0,7,3] [] Required := by
  refine advance 10 12 ?_ step114029
  decide +kernel

theorem step61312 : Forces 13 101 10 [1,5,0,0,4,8,0,9,2,0,7,3] [] Required := by
  refine priced 10 [(1,p 0x19314918a41524e612728d34518828c2)] ?_
  decide +kernel

theorem step61313 : Forces 13 101 10 [1,5,0,0,4,8,0,0,2,9,7,3] [] Required := by
  refine priced 3 [(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step28758 : Forces 13 101 9 [1,5,0,0,4,8,0,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step61308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61309⟩, step61310⟩, True.intro⟩, True.intro⟩, step61311⟩, step61312⟩, True.intro⟩, step61313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61314 : Forces 13 101 10 [1,5,0,0,4,0,8,0,2,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step181946 : Forces 13 101 12 [1,5,9,0,4,0,8,0,2,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step181947 : Forces 13 101 12 [1,5,9,11,4,0,8,0,2,0,7,3] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step181948 : Forces 13 101 12 [1,5,9,0,4,11,8,0,2,0,7,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step181949 : Forces 13 101 12 [1,5,9,0,4,0,8,11,2,0,7,3] [] Required := by
  refine priced 42 [(1,p 0xc98a48c520628e4c931478c41852082902),(2,p 0xc98a48c520528e4c931478c41852082902),(1,p 0xc98a48c520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step181950 : Forces 13 101 12 [1,5,9,0,4,0,8,0,2,11,7,3] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a2c420c2104)] ?_
  decide +kernel

theorem step114030 : Forces 13 101 11 [1,5,9,0,4,0,8,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step181946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181947⟩, True.intro⟩, step181948⟩, True.intro⟩, step181949⟩, True.intro⟩, step181950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61315 : Forces 13 101 10 [1,5,9,0,4,0,8,0,2,0,7,3] [] Required := by
  refine advance 10 12 ?_ step114030
  decide +kernel

theorem step61316 : Forces 13 101 10 [1,5,0,9,4,0,8,0,2,0,7,3] [] Required := by
  refine priced 17 [(1,p 0x19314932520e4c9314398834518828c2),(1,p 0x1931492a4a0e3c731439882c418820c2)] ?_
  decide +kernel

theorem step181951 : Forces 13 101 12 [1,5,0,0,4,9,8,0,2,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step181952 : Forces 13 101 12 [1,5,11,0,4,9,8,0,2,0,7,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step269729 : Forces 13 101 13 [1,5,0,11,4,9,8,0,2,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269730 : Forces 13 101 13 [1,5,12,11,4,9,8,0,2,0,7,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step269731 : Forces 13 101 13 [1,5,0,11,4,9,8,12,2,0,7,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step269732 : Forces 13 101 13 [1,5,0,11,4,9,8,0,2,12,7,3] [] Required := by
  refine collision 3 6 8 12 24 ?_
  decide +kernel

theorem step181953 : Forces 13 101 12 [1,5,0,11,4,9,8,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step269729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269731⟩, True.intro⟩, step269732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181954 : Forces 13 101 12 [1,5,0,0,4,9,8,11,2,0,7,3] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step181955 : Forces 13 101 12 [1,5,0,0,4,9,8,0,2,11,7,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step114031 : Forces 13 101 11 [1,5,0,0,4,9,8,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step181951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181952⟩, step181953⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181954⟩, True.intro⟩, step181955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61317 : Forces 13 101 10 [1,5,0,0,4,9,8,0,2,0,7,3] [] Required := by
  refine advance 10 12 ?_ step114031
  decide +kernel

theorem step61318 : Forces 13 101 10 [1,5,0,0,4,0,8,9,2,0,7,3] [] Required := by
  refine priced 10000 [(333,p 0x19314918a40b51c992628f34518828c2),(334,p 0x19314918a40a51c992628d34518828c2),(333,p 0xc98a48c520990628d2c518828c2),(333,p 0x631818c6)] ?_
  decide +kernel

theorem step61319 : Forces 13 101 10 [1,5,0,0,4,0,8,0,2,9,7,3] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step28759 : Forces 13 101 9 [1,5,0,0,4,0,8,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step61314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61315⟩, step61316⟩, True.intro⟩, step61317⟩, True.intro⟩, step61318⟩, True.intro⟩, step61319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28760 : Forces 13 101 9 [1,5,0,0,4,0,0,8,2,0,7,3] [] Required := by
  refine collision 7 9 10 12 10 ?_
  decide +kernel

theorem step28761 : Forces 13 101 9 [1,5,0,0,4,0,0,0,2,8,7,3] [] Required := by
  refine collision 8 10 10 12 10 ?_
  decide +kernel

theorem step13169 : Forces 13 101 8 [1,5,0,0,4,0,0,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step28755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28756⟩, step28757⟩, True.intro⟩, step28758⟩, step28759⟩, step28760⟩, True.intro⟩, step28761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6141 : Forces 13 101 7 [1,5,0,0,4,0,0,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step13162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13163⟩, step13164⟩, True.intro⟩, step13165⟩, step13166⟩, step13167⟩, True.intro⟩, step13168⟩, step13169⟩, True.intro⟩
  decide +kernel

theorem step2367 : Forces 13 101 6 [1,5,0,0,4,0,0,0,2,0,0,3] [] Required := by
  refine advance 0 2 ?_ step6141
  decide +kernel

end Pure13L101
