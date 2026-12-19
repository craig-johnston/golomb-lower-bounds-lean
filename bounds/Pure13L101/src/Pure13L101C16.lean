import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10293 : Forces 13 101 8 [1,2,0,6,0,0,4,0,0,0,0,5] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c9a239482c518828c2),(1,p 0x196594c941c89e314824418820c2),(1,p 0x196534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step10294 : Forces 13 101 8 [1,2,7,6,0,0,4,0,0,0,0,5] [] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4d11ca40a51852882942),(1,p 0x196594c941c89e3148),(1,p 0x196534c841c79a2948)] ?_
  decide +kernel

theorem step10295 : Forces 13 101 8 [1,2,0,6,7,0,4,0,0,0,0,5] [] Required := by
  refine priced 10000 [(180,p 0xcb2cb2620e54931441883c718838c2),(541,p 0xcb2cb24a0e4c831439882c518828c2),(270,p 0xcb2caa4a0e44731439882c518828c2),(901,p 0x2e5294)] ?_
  decide +kernel

theorem step10296 : Forces 13 101 8 [1,2,0,6,0,7,4,0,0,0,0,5] [] Required := by
  refine priced 6 [(1,p 0xcb2baa4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step10297 : Forces 13 101 8 [1,2,0,6,0,0,4,7,0,0,0,5] [] Required := by
  refine priced 10001 [(167,p 0xcb2c98940b49c9a241482c518828c2),(500,p 0xcb2c96940a49c9a241482c518828c2),(333,p 0xcb2b94940949c89e314824418820c2),(333,p 0x6595494a089a294824418820c2),(334,p 0x2e5294)] ?_
  decide +kernel

theorem step10298 : Forces 13 101 8 [1,2,0,6,0,0,4,0,7,0,0,5] [] Required := by
  refine priced 9 [(1,p 0xcb262925ca41c99e39482c518828c2)] ?_
  decide +kernel

theorem step21913 : Forces 13 101 9 [1,2,0,6,0,0,4,0,0,7,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step21914 : Forces 13 101 9 [1,2,8,6,0,0,4,0,0,7,0,5] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4d11ca40a51852882942),(1,p 0xc98b5194c941c89e3148),(1,p 0xc98b5134c841c79a2948)] ?_
  decide +kernel

theorem step21915 : Forces 13 101 9 [1,2,0,6,8,0,4,0,0,7,0,5] [] Required := by
  refine priced 10003 [(167,p 0x64c5a8cb2620e54931441883c718838c2),(333,p 0x64c5a8cb2520e4c831439882c518828c2),(167,p 0x64c5a8caa520e44831439882c518828c2),(333,p 0x64c5a8caa4a0e44831439882c518828c2)] ?_
  decide +kernel

theorem step21916 : Forces 13 101 9 [1,2,0,6,0,8,4,0,0,7,0,5] [] Required := by
  refine priced 10002 [(1250,p 0x64c5a8caa4a0e21061e394824418820c2),(417,p 0x64c5a8aa6420e21061e394824418820c2),(833,p 0xb5ac4210)] ?_
  decide +kernel

theorem step21917 : Forces 13 101 9 [1,2,0,6,0,0,4,8,0,7,0,5] [] Required := by
  refine priced 33 [(3,p 0x64c5a8c96940a49c9a239482c518828c2),(1,p 0x3262d45494a089a294824418820c2),(2,p 0xb5ac318c)] ?_
  decide +kernel

theorem step21918 : Forces 13 101 9 [1,2,0,6,0,0,4,0,8,7,0,5] [] Required := by
  refine priced 10001 [(556,p 0x64c5a862d264b41c99e39482c518828c2),(555,p 0x64c5a862d254a41c89e39482c518828c2)] ?_
  decide +kernel

theorem step49601 : Forces 13 101 10 [1,2,0,6,0,0,4,0,0,7,8,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step49602 : Forces 13 101 10 [1,2,9,6,0,0,4,0,0,7,8,5] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step49603 : Forces 13 101 10 [1,2,0,6,9,0,4,0,0,7,8,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step49604 : Forces 13 101 10 [1,2,0,6,0,9,4,0,0,7,8,5] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step49605 : Forces 13 101 10 [1,2,0,6,0,0,4,9,0,7,8,5] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step49606 : Forces 13 101 10 [1,2,0,6,0,0,4,0,9,7,8,5] [] Required := by
  refine priced 10003 [(714,p 0x5ca41c89e39482c518820c2),(715,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step21919 : Forces 13 101 9 [1,2,0,6,0,0,4,0,0,7,8,5] [] Required := by
  refine splitGap ?_ step49601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49602⟩, True.intro⟩, step49603⟩, step49604⟩, True.intro⟩, step49605⟩, step49606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10299 : Forces 13 101 8 [1,2,0,6,0,0,4,0,0,7,0,5] [] Required := by
  refine splitGap ?_ step21913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21914⟩, True.intro⟩, step21915⟩, step21916⟩, True.intro⟩, step21917⟩, step21918⟩, True.intro⟩, step21919⟩, True.intro⟩
  decide +kernel

theorem step21920 : Forces 13 101 9 [1,2,0,6,0,0,4,0,0,0,7,5] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step21921 : Forces 13 101 9 [1,2,8,6,0,0,4,0,0,0,7,5] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4d11ca40a51852882942),(1,p 0x6594c941c89e3148),(1,p 0x6534c841c79a2948)] ?_
  decide +kernel

theorem step21922 : Forces 13 101 9 [1,2,0,6,8,0,4,0,0,0,7,5] [] Required := by
  refine priced 10002 [(641,p 0x32cae520e4c831441882c518828c2),(385,p 0x32caa4a0e44731439882c518828c2),(128,p 0x32ca64a0e447314398824418820c2)] ?_
  decide +kernel

theorem step21923 : Forces 13 101 9 [1,2,0,6,0,8,4,0,0,0,7,5] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step21924 : Forces 13 101 9 [1,2,0,6,0,0,4,8,0,0,7,5] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step21925 : Forces 13 101 9 [1,2,0,6,0,0,4,0,8,0,7,5] [] Required := by
  refine priced 16 [(1,p 0x3262925ca41c99e39482c518828c2),(1,p 0x32629254941c99e39482c418820c2)] ?_
  decide +kernel

theorem step49607 : Forces 13 101 10 [1,2,0,6,0,0,4,0,0,8,7,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step49608 : Forces 13 101 10 [1,2,9,6,0,0,4,0,0,8,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step49609 : Forces 13 101 10 [1,2,0,6,9,0,4,0,0,8,7,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step100254 : Forces 13 101 11 [1,2,0,6,0,9,4,0,0,8,7,5] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step100255 : Forces 13 101 11 [1,2,10,6,0,9,4,0,0,8,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step100256 : Forces 13 101 11 [1,2,0,6,10,9,4,0,0,8,7,5] [] Required := by
  refine priced 10002 [(476,p 0x657290712830841442082c518828c2),(476,p 0x194c941c420c24418820c2),(477,p 0x174c941c420c24418820c2)] ?_
  decide +kernel

theorem step165754 : Forces 13 101 12 [1,2,0,6,0,9,4,10,0,8,7,5] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step165755 : Forces 13 101 12 [1,2,11,6,0,9,4,10,0,8,7,5] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step165756 : Forces 13 101 12 [1,2,0,6,11,9,4,10,0,8,7,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step165757 : Forces 13 101 12 [1,2,0,6,0,9,4,10,11,8,7,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step100257 : Forces 13 101 11 [1,2,0,6,0,9,4,10,0,8,7,5] [] Required := by
  refine splitGap ?_ step165754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165755⟩, True.intro⟩, step165756⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165757⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100258 : Forces 13 101 11 [1,2,0,6,0,9,4,0,10,8,7,5] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step49610 : Forces 13 101 10 [1,2,0,6,0,9,4,0,0,8,7,5] [] Required := by
  refine splitGap ?_ step100254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100255⟩, True.intro⟩, step100256⟩, True.intro⟩, True.intro⟩, step100257⟩, step100258⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100259 : Forces 13 101 11 [1,2,0,6,0,0,4,9,0,8,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step100260 : Forces 13 101 11 [1,2,10,6,0,0,4,9,0,8,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step100261 : Forces 13 101 11 [1,2,0,6,10,0,4,9,0,8,7,5] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step165758 : Forces 13 101 12 [1,2,0,6,0,10,4,9,0,8,7,5] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step165759 : Forces 13 101 12 [1,2,11,6,0,10,4,9,0,8,7,5] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step165760 : Forces 13 101 12 [1,2,0,6,11,10,4,9,0,8,7,5] [] Required := by
  refine priced 9999 [(833,p 0xc96940a49c4a4c2c518828c2),(417,p 0x5494a04a4e24418820c2)] ?_
  decide +kernel

theorem step165761 : Forces 13 101 12 [1,2,0,6,0,10,4,9,11,8,7,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step100262 : Forces 13 101 11 [1,2,0,6,0,10,4,9,0,8,7,5] [] Required := by
  refine splitGap ?_ step165758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165759⟩, True.intro⟩, step165760⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165761⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100263 : Forces 13 101 11 [1,2,0,6,0,0,4,9,10,8,7,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step49611 : Forces 13 101 10 [1,2,0,6,0,0,4,9,0,8,7,5] [] Required := by
  refine splitGap ?_ step100259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100260⟩, True.intro⟩, step100261⟩, step100262⟩, True.intro⟩, True.intro⟩, step100263⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49612 : Forces 13 101 10 [1,2,0,6,0,0,4,0,9,8,7,5] [] Required := by
  refine priced 10003 [(714,p 0x5ca41c89e39482c518820c2),(715,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step21926 : Forces 13 101 9 [1,2,0,6,0,0,4,0,0,8,7,5] [] Required := by
  refine splitGap ?_ step49607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49608⟩, True.intro⟩, step49609⟩, step49610⟩, True.intro⟩, step49611⟩, step49612⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10300 : Forces 13 101 8 [1,2,0,6,0,0,4,0,0,0,7,5] [] Required := by
  refine splitGap ?_ step21920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21921⟩, True.intro⟩, step21922⟩, step21923⟩, True.intro⟩, step21924⟩, step21925⟩, step21926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4124 : Forces 13 101 7 [1,2,0,6,0,0,4,0,0,0,0,5] [] Required := by
  refine splitGap ?_ step10293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10294⟩, True.intro⟩, step10295⟩, step10296⟩, True.intro⟩, step10297⟩, step10298⟩, step10299⟩, step10300⟩, True.intro⟩
  decide +kernel

theorem step10301 : Forces 13 101 8 [1,2,0,0,6,0,4,0,0,0,0,5] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c990628f2c518828c2),(1,p 0x196594c941c88e628d24418820c2),(1,p 0x196534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step10302 : Forces 13 101 8 [1,2,7,0,6,0,4,0,0,0,0,5] [] Required := by
  refine priced 9998 [(172,p 0xcb2cb2620e54931478e41872083902),(690,p 0xcb2caa520e44831468a41852082902),(345,p 0x32caa990838f1cc5162106),(862,p 0x6554c8420318c)] ?_
  decide +kernel

theorem step10303 : Forces 13 101 8 [1,2,0,7,6,0,4,0,0,0,0,5] [] Required := by
  refine priced 10000 [(180,p 0xcb2cb2620e54931441883c718838c2),(541,p 0xcb2cb24a0e4c831439882c518828c2),(270,p 0xcb2caa4a0e44731439882c518828c2),(901,p 0x2e5294)] ?_
  decide +kernel

theorem step10304 : Forces 13 101 8 [1,2,0,0,6,7,4,0,0,0,0,5] [] Required := by
  refine priced 9998 [(267,p 0xcb2cb2620e2d061482913c718838c2),(266,p 0xcb2cb25a0e290614828f3c718838c2),(534,p 0x32caa890838b1c318818c2),(133,p 0xcaea9084091c318818c2)] ?_
  decide +kernel

theorem step10305 : Forces 13 101 8 [1,2,0,0,6,0,4,7,0,0,0,5] [] Required := by
  refine priced 9999 [(952,p 0xcb2c96940a49c990628f2c518828c2),(477,p 0x195c94a478c62891c318818c2),(476,p 0x2e5294)] ?_
  decide +kernel

theorem step21927 : Forces 13 101 9 [1,2,0,0,6,0,4,0,7,0,0,5] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step21928 : Forces 13 101 9 [1,2,8,0,6,0,4,0,7,0,0,5] [] Required := by
  refine priced 9 [(1,p 0x65931492a520e4c831468a41852082902),(1,p 0x64a528318c)] ?_
  decide +kernel

theorem step21929 : Forces 13 101 9 [1,2,0,8,6,0,4,0,7,0,0,5] [] Required := by
  refine priced 9997 [(145,p 0x6593149325a0e54931441883c718838c2),(652,p 0x6593149324a0e4c831439882c518828c2),(217,p 0x65931492a4a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step21930 : Forces 13 101 9 [1,2,0,0,6,8,4,0,7,0,0,5] [] Required := by
  refine priced 10003 [(458,p 0x659314932620e2d061482913c718838c2),(153,p 0x65931492a4a0e250610828f34518828c2),(534,p 0x65729491084091c318818c2),(458,p 0x2e5294)] ?_
  decide +kernel

theorem step21931 : Forces 13 101 9 [1,2,0,0,6,0,4,8,7,0,0,5] [] Required := by
  refine priced 10 [(1,p 0x659314916a40a51c992628f2c518828c2),(1,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step21932 : Forces 13 101 9 [1,2,0,0,6,0,4,0,7,8,0,5] [] Required := by
  refine priced 10001 [(833,p 0x64c5a862d25ca41c890628f2c518828c2),(834,p 0x64c5a85ad24c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step49613 : Forces 13 101 10 [1,2,0,0,6,0,4,0,7,0,8,5] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step100264 : Forces 13 101 11 [1,2,9,0,6,0,4,0,7,0,8,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step100265 : Forces 13 101 11 [1,2,9,10,6,0,4,0,7,0,8,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step100266 : Forces 13 101 11 [1,2,9,0,6,10,4,0,7,0,8,5] [] Required := by
  refine priced 9 [(1,p 0xc98a495250710830841468a41852082902),(2,p 0xa5284210)] ?_
  decide +kernel

theorem step100267 : Forces 13 101 11 [1,2,9,0,6,0,4,10,7,0,8,5] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c5205a8e4c931478a41852082902),(527,p 0xc98a48a520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step100268 : Forces 13 101 11 [1,2,9,0,6,0,4,0,7,10,8,5] [] Required := by
  refine priced 10001 [(1667,p 0x264a0e3c731458841842082102),(833,p 0x264a0e3c73142908)] ?_
  decide +kernel

theorem step49614 : Forces 13 101 10 [1,2,9,0,6,0,4,0,7,0,8,5] [] Required := by
  refine splitGap ?_ step100264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100265⟩, True.intro⟩, step100266⟩, True.intro⟩, step100267⟩, True.intro⟩, step100268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49615 : Forces 13 101 10 [1,2,0,9,6,0,4,0,7,0,8,5] [] Required := by
  refine priced 9999 [(833,p 0x1931492e520e4c831439882c518828c2),(278,p 0x1931492a4a0e44731439882c518828c2),(556,p 0xa528318c)] ?_
  decide +kernel

theorem step49616 : Forces 13 101 10 [1,2,0,0,6,9,4,0,7,0,8,5] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step49617 : Forces 13 101 10 [1,2,0,0,6,0,4,9,7,0,8,5] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step49618 : Forces 13 101 10 [1,2,0,0,6,0,4,0,7,9,8,5] [] Required := by
  refine priced 10000 [(686,p 0x5ca41c990628f2c518828c2),(98,p 0x54941c88e628f2c518828c2),(196,p 0x4c941c78e628b24418820c2),(589,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step21933 : Forces 13 101 9 [1,2,0,0,6,0,4,0,7,0,8,5] [] Required := by
  refine splitGap ?_ step49613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49614⟩, step49615⟩, True.intro⟩, step49616⟩, True.intro⟩, step49617⟩, True.intro⟩, step49618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10306 : Forces 13 101 8 [1,2,0,0,6,0,4,0,7,0,0,5] [] Required := by
  refine splitGap ?_ step21927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21928⟩, step21929⟩, True.intro⟩, step21930⟩, True.intro⟩, step21931⟩, True.intro⟩, step21932⟩, step21933⟩, True.intro⟩
  decide +kernel

theorem step21934 : Forces 13 101 9 [1,2,0,0,6,0,4,0,0,7,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step21935 : Forces 13 101 9 [1,2,8,0,6,0,4,0,0,7,0,5] [] Required := by
  refine priced 9998 [(217,p 0x64c5a8cae520e44831478a41852082902),(544,p 0x64c5a8caa520e44831478a41852082902),(217,p 0x64c5a8caa520e44831458a41852082902),(652,p 0x64c5a8aa6420e3c73142108)] ?_
  decide +kernel

theorem step21936 : Forces 13 101 9 [1,2,0,8,6,0,4,0,0,7,0,5] [] Required := by
  refine priced 10003 [(167,p 0x64c5a8cb2620e54931441883c718838c2),(333,p 0x64c5a8cb2520e4c831439882c518828c2),(167,p 0x64c5a8caa520e44831439882c518828c2),(333,p 0x64c5a8caa4a0e44831439882c518828c2)] ?_
  decide +kernel

theorem step21937 : Forces 13 101 9 [1,2,0,0,6,8,4,0,0,7,0,5] [] Required := by
  refine priced 10006 [(417,p 0x64c5a8cb2620e2d061482913c718838c2),(1250,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step21938 : Forces 13 101 9 [1,2,0,0,6,0,4,8,0,7,0,5] [] Required := by
  refine priced 10000 [(833,p 0x64c5a8c96940a49c890628f2c518828c2),(834,p 0x3262d45494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step21939 : Forces 13 101 9 [1,2,0,0,6,0,4,0,8,7,0,5] [] Required := by
  refine priced 10001 [(833,p 0x64c5a862d25ca41c890628f2c518828c2),(834,p 0x64c5a85ad24c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step49619 : Forces 13 101 10 [1,2,0,0,6,0,4,0,0,7,8,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step49620 : Forces 13 101 10 [1,2,9,0,6,0,4,0,0,7,8,5] [] Required := by
  refine priced 10 [(1,p 0xcaa520e44831468a41852082902),(1,p 0xaa2420e3c63142108)] ?_
  decide +kernel

theorem step49621 : Forces 13 101 10 [1,2,0,9,6,0,4,0,0,7,8,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step49622 : Forces 13 101 10 [1,2,0,0,6,9,4,0,0,7,8,5] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step49623 : Forces 13 101 10 [1,2,0,0,6,0,4,9,0,7,8,5] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step49624 : Forces 13 101 10 [1,2,0,0,6,0,4,0,9,7,8,5] [] Required := by
  refine priced 10000 [(686,p 0x5ca41c990628f2c518828c2),(98,p 0x54941c88e628f2c518828c2),(196,p 0x4c941c78e628b24418820c2),(589,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step21940 : Forces 13 101 9 [1,2,0,0,6,0,4,0,0,7,8,5] [] Required := by
  refine splitGap ?_ step49619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49620⟩, step49621⟩, True.intro⟩, step49622⟩, True.intro⟩, step49623⟩, step49624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10307 : Forces 13 101 8 [1,2,0,0,6,0,4,0,0,7,0,5] [] Required := by
  refine splitGap ?_ step21934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21935⟩, step21936⟩, True.intro⟩, step21937⟩, True.intro⟩, step21938⟩, step21939⟩, True.intro⟩, step21940⟩, True.intro⟩
  decide +kernel

theorem step21941 : Forces 13 101 9 [1,2,0,0,6,0,4,0,0,0,7,5] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step21942 : Forces 13 101 9 [1,2,8,0,6,0,4,0,0,0,7,5] [] Required := by
  refine priced 9 [(1,p 0x32caa4a0e44831468a41852082902),(2,p 0x154c8420318c)] ?_
  decide +kernel

theorem step21943 : Forces 13 101 9 [1,2,0,8,6,0,4,0,0,0,7,5] [] Required := by
  refine priced 10002 [(641,p 0x32cae520e4c831441882c518828c2),(385,p 0x32caa4a0e44731439882c518828c2),(128,p 0x32ca64a0e447314398824418820c2)] ?_
  decide +kernel

theorem step21944 : Forces 13 101 9 [1,2,0,0,6,8,4,0,0,0,7,5] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step21945 : Forces 13 101 9 [1,2,0,0,6,0,4,8,0,0,7,5] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step49625 : Forces 13 101 10 [1,2,0,0,6,0,4,0,8,0,7,5] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step49626 : Forces 13 101 10 [1,2,9,0,6,0,4,0,8,0,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step49627 : Forces 13 101 10 [1,2,0,9,6,0,4,0,8,0,7,5] [] Required := by
  refine priced 9999 [(833,p 0x1931492e520e4c831439882c518828c2),(278,p 0x1931492a4a0e44731439882c518828c2),(556,p 0xa528318c)] ?_
  decide +kernel

theorem step100269 : Forces 13 101 11 [1,2,0,0,6,9,4,0,8,0,7,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step100270 : Forces 13 101 11 [1,2,10,0,6,9,4,0,8,0,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step100271 : Forces 13 101 11 [1,2,0,10,6,9,4,0,8,0,7,5] [] Required := by
  refine priced 9997 [(476,p 0xc98a4992d07128309414420834618830c2),(476,p 0x64c524a928388418420a2c518828c2),(1429,p 0x5294)] ?_
  decide +kernel

theorem step100272 : Forces 13 101 11 [1,2,0,0,6,9,4,10,8,0,7,5] [] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step100273 : Forces 13 101 11 [1,2,0,0,6,9,4,0,8,10,7,5] [] Required := by
  refine priced 9999 [(833,p 0x2a520e250610828f2c518828c2),(834,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step49628 : Forces 13 101 10 [1,2,0,0,6,9,4,0,8,0,7,5] [] Required := by
  refine splitGap ?_ step100269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100270⟩, step100271⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100272⟩, True.intro⟩, step100273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49629 : Forces 13 101 10 [1,2,0,0,6,0,4,9,8,0,7,5] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step100274 : Forces 13 101 11 [1,2,0,0,6,0,4,0,8,9,7,5] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step100275 : Forces 13 101 11 [1,2,10,0,6,0,4,0,8,9,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step100276 : Forces 13 101 11 [1,2,0,10,6,0,4,0,8,9,7,5] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step100277 : Forces 13 101 11 [1,2,0,0,6,10,4,0,8,9,7,5] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step100278 : Forces 13 101 11 [1,2,0,0,6,0,4,10,8,9,7,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step49630 : Forces 13 101 10 [1,2,0,0,6,0,4,0,8,9,7,5] [] Required := by
  refine splitGap ?_ step100274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100275⟩, step100276⟩, True.intro⟩, step100277⟩, True.intro⟩, step100278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21946 : Forces 13 101 9 [1,2,0,0,6,0,4,0,8,0,7,5] [] Required := by
  refine splitGap ?_ step49625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49626⟩, step49627⟩, True.intro⟩, step49628⟩, True.intro⟩, step49629⟩, True.intro⟩, step49630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49631 : Forces 13 101 10 [1,2,0,0,6,0,4,0,0,8,7,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step49632 : Forces 13 101 10 [1,2,9,0,6,0,4,0,0,8,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step49633 : Forces 13 101 10 [1,2,0,9,6,0,4,0,0,8,7,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step49634 : Forces 13 101 10 [1,2,0,0,6,9,4,0,0,8,7,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step100279 : Forces 13 101 11 [1,2,0,0,6,0,4,9,0,8,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step100280 : Forces 13 101 11 [1,2,10,0,6,0,4,9,0,8,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step100281 : Forces 13 101 11 [1,2,0,10,6,0,4,9,0,8,7,5] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step100282 : Forces 13 101 11 [1,2,0,0,6,10,4,9,0,8,7,5] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step100283 : Forces 13 101 11 [1,2,0,0,6,0,4,9,10,8,7,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step49635 : Forces 13 101 10 [1,2,0,0,6,0,4,9,0,8,7,5] [] Required := by
  refine splitGap ?_ step100279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100280⟩, step100281⟩, True.intro⟩, step100282⟩, True.intro⟩, True.intro⟩, step100283⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100284 : Forces 13 101 11 [1,2,0,0,6,0,4,0,9,8,7,5] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step100285 : Forces 13 101 11 [1,2,10,0,6,0,4,0,9,8,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step100286 : Forces 13 101 11 [1,2,0,10,6,0,4,0,9,8,7,5] [] Required := by
  refine priced 9 [(1,p 0x2e520e44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step100287 : Forces 13 101 11 [1,2,0,0,6,10,4,0,9,8,7,5] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step100288 : Forces 13 101 11 [1,2,0,0,6,0,4,10,9,8,7,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step49636 : Forces 13 101 10 [1,2,0,0,6,0,4,0,9,8,7,5] [] Required := by
  refine splitGap ?_ step100284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100285⟩, step100286⟩, True.intro⟩, step100287⟩, True.intro⟩, step100288⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21947 : Forces 13 101 9 [1,2,0,0,6,0,4,0,0,8,7,5] [] Required := by
  refine splitGap ?_ step49631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49632⟩, step49633⟩, True.intro⟩, step49634⟩, True.intro⟩, step49635⟩, step49636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10308 : Forces 13 101 8 [1,2,0,0,6,0,4,0,0,0,7,5] [] Required := by
  refine splitGap ?_ step21941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21942⟩, step21943⟩, True.intro⟩, step21944⟩, True.intro⟩, step21945⟩, step21946⟩, step21947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4125 : Forces 13 101 7 [1,2,0,0,6,0,4,0,0,0,0,5] [] Required := by
  refine splitGap ?_ step10301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10302⟩, step10303⟩, True.intro⟩, step10304⟩, True.intro⟩, step10305⟩, step10306⟩, step10307⟩, step10308⟩, True.intro⟩
  decide +kernel

end Pure13L101
