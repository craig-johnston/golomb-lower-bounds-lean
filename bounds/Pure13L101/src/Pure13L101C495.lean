import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13289 : Forces 13 101 8 [1,3,0,0,0,0,6,0,0,2,0,5] [7] Required := by
  refine priced 18 [(1,p 0x19316a32c92839344f2c518828c2),(1,p 0x19316a3299283913cd24418820c2),(1,p 0x19316a26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step13290 : Forces 13 101 8 [1,3,7,0,0,0,6,0,0,2,0,5] [] Required := by
  refine priced 9998 [(213,p 0xc98b51954a41c9a278a41852082902),(425,p 0xc98b51954a41c8a268a41852082902),(319,p 0xc98b51954a41c8a258a41842082102),(1064,p 0x3262d455121071e6922106)] ?_
  decide +kernel

theorem step28938 : Forces 13 101 9 [1,3,0,7,0,0,6,0,0,2,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step28939 : Forces 13 101 9 [1,3,8,7,0,0,6,0,0,2,0,5] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb25a0e55320a41051862883142),(104,p 0x64c5a8cb25a0e5531ca40e51862883142),(48,p 0x64c5a8cb25a0e5511ca40e51862883142),(19,p 0x64c5a8cb25a0e4511ca40e51852882942),(200,p 0x64c5a8cb25a0e45118a40c51852882942),(200,p 0x64c5a8cb2520e45118a40c51852882942),(19,p 0x64c5a8cae520e45118a40c51852882942),(19,p 0x64c5a8cae420e44f18a40a51852882942),(57,p 0x19316a32b9083913c52902946),(38,p 0x19316a32a9083913c52902946),(19,p 0x19316a2aa9083913452902946),(915,p 0x3262d455121071e314a)] ?_
  decide +kernel

theorem step28940 : Forces 13 101 9 [1,3,0,7,8,0,6,0,0,2,0,5] [] Required := by
  refine priced 9999 [(196,p 0x64c5a8cae520e44831439882c518828c2),(784,p 0x64c5a8caa520e44831439882c518828c2),(196,p 0x64c5a8caa520e448314398824418820c2),(197,p 0x3262d455121071e318a)] ?_
  decide +kernel

theorem step28941 : Forces 13 101 9 [1,3,0,7,0,8,6,0,0,2,0,5] [] Required := by
  refine priced 9999 [(244,p 0x64c5a8cae520e21062239482c518828c2),(244,p 0x64c5a8cae520e21062239482c418820c2),(244,p 0x64c5a8caa520e21062239482c418820c2),(731,p 0x64c5a8baa420e21061e314824418820c2)] ?_
  decide +kernel

theorem step28942 : Forces 13 101 9 [1,3,0,7,0,0,6,8,0,2,0,5] [] Required := by
  refine priced 10000 [(323,p 0x64c5a8c98940b49caa2414834518828c2),(322,p 0x64c5a8c96940a49c8a239482c518828c2),(484,p 0x3262d45ca4a089e314824418820c2),(161,p 0x3262d45494a089a294824418820c2)] ?_
  decide +kernel

theorem step28943 : Forces 13 101 9 [1,3,0,7,0,0,6,0,8,2,0,5] [] Required := by
  refine priced 33 [(1,p 0x64c5a862d264a41c9a239482c518828c2),(1,p 0x64c5a862d25c941c89e314824418820c2),(3,p 0x64c5a862d24c941c89e314824418820c2)] ?_
  decide +kernel

theorem step61617 : Forces 13 101 10 [1,3,0,7,0,0,6,0,0,2,8,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step61618 : Forces 13 101 10 [1,3,9,7,0,0,6,0,0,2,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step61619 : Forces 13 101 10 [1,3,0,7,9,0,6,0,0,2,8,5] [] Required := by
  refine priced 9 [(1,p 0xcae520e44831439882c518828c2)] ?_
  decide +kernel

theorem step61620 : Forces 13 101 10 [1,3,0,7,0,9,6,0,0,2,8,5] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step61621 : Forces 13 101 10 [1,3,0,7,0,0,6,9,0,2,8,5] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step61622 : Forces 13 101 10 [1,3,0,7,0,0,6,0,9,2,8,5] [] Required := by
  refine priced 25 [(1,p 0x64a41c99e39482c418820c2),(3,p 0x54941c79e314824418820c2),(2,p 0x1a294a)] ?_
  decide +kernel

theorem step28944 : Forces 13 101 9 [1,3,0,7,0,0,6,0,0,2,8,5] [] Required := by
  refine splitGap ?_ step61617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61618⟩, True.intro⟩, step61619⟩, step61620⟩, True.intro⟩, step61621⟩, step61622⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13291 : Forces 13 101 8 [1,3,0,7,0,0,6,0,0,2,0,5] [] Required := by
  refine splitGap ?_ step28938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28939⟩, True.intro⟩, step28940⟩, step28941⟩, True.intro⟩, step28942⟩, step28943⟩, True.intro⟩, step28944⟩, True.intro⟩
  decide +kernel

theorem step13292 : Forces 13 101 8 [1,3,0,0,7,0,6,0,0,2,0,5] [] Required := by
  refine priced 10000 [(833,p 0xc98b5195cb41c890628f2c518828c2),(834,p 0xc98b51544841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step13293 : Forces 13 101 8 [1,3,0,0,0,7,6,0,0,2,0,5] [] Required := by
  refine priced 10002 [(476,p 0xc98b51954a41c420c44f24418820c2),(476,p 0xc98b51954841c420c3cd24418820c2),(477,p 0xc98b51754841c420c3cd24418820c2),(476,p 0xc98b51544841c420c3cb1c318818c2)] ?_
  decide +kernel

theorem step28945 : Forces 13 101 9 [1,3,0,0,0,0,6,7,0,2,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step28946 : Forces 13 101 9 [1,3,8,0,0,0,6,7,0,2,0,5] [] Required := by
  refine priced 20 [(1,p 0x64c5a8c98940a49c8a268a41852082902),(2,p 0x64c5a8a94940949c8a258841842082102),(1,p 0x64c5a86962108)] ?_
  decide +kernel

theorem step28947 : Forces 13 101 9 [1,3,0,8,0,0,6,7,0,2,0,5] [] Required := by
  refine priced 9999 [(192,p 0x64c5a8c98940b49caa2414834518828c2),(385,p 0x64c5a8c96940a49c8a239482c518828c2),(192,p 0x64c5a8b94940949c89e314824418820c2),(577,p 0x3262d45ca4a089e314824418820c2)] ?_
  decide +kernel

theorem step28948 : Forces 13 101 9 [1,3,0,0,8,0,6,7,0,2,0,5] [] Required := by
  refine priced 10002 [(208,p 0x64c5a8c98940b49c990628f2c518828c2),(695,p 0x64c5a8c96940a49c890628f2c518828c2),(347,p 0xc98b50a4a488e628b1c318818c2),(278,p 0xc98b50a4a478c62891c318818c2)] ?_
  decide +kernel

theorem step28949 : Forces 13 101 9 [1,3,0,0,0,8,6,7,0,2,0,5] [] Required := by
  refine priced 10002 [(233,p 0x64c5a8c98940b49c524c45134518828c2),(232,p 0x3262d464b4a0524e44f24418820c2),(698,p 0x19316a2e52503cd24418820c2),(697,p 0x64c5a8525234b1c318818c2)] ?_
  decide +kernel

theorem step28950 : Forces 13 101 9 [1,3,0,0,0,0,6,7,8,2,0,5] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step28951 : Forces 13 101 9 [1,3,0,0,0,0,6,7,0,2,8,5] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step13294 : Forces 13 101 8 [1,3,0,0,0,0,6,7,0,2,0,5] [] Required := by
  refine splitGap ?_ step28945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28946⟩, step28947⟩, step28948⟩, step28949⟩, True.intro⟩, True.intro⟩, step28950⟩, True.intro⟩, step28951⟩, True.intro⟩
  decide +kernel

theorem step13295 : Forces 13 101 8 [1,3,0,0,0,0,6,0,7,2,0,5] [] Required := by
  refine priced 10002 [(417,p 0xc98b50c5a4a9483933cf2c518828c2),(139,p 0xc98b50c5a4a9483933cf2c418820c2),(277,p 0xc98b50c5a4a9483913cd2c418820c2),(278,p 0xc98b50c5a499283913cd24418820c2),(556,p 0xc98b50c5a4992838f3cb1c318818c2)] ?_
  decide +kernel

theorem step28952 : Forces 13 101 9 [1,3,0,0,0,0,6,0,0,2,7,5] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step28953 : Forces 13 101 9 [1,3,8,0,0,0,6,0,0,2,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step114426 : Forces 13 101 11 [1,3,0,8,0,0,6,0,0,2,7,5] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step114427 : Forces 13 101 11 [1,3,10,8,0,0,6,0,0,2,7,5] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step114428 : Forces 13 101 11 [1,3,0,8,10,0,6,0,0,2,7,5] [] Required := by
  refine priced 10000 [(455,p 0xcae520e44831439882c518828c2),(454,p 0xcae520e44731439882c418820c2),(909,p 0x55121071e318a1c318818c2),(455,p 0x8420318c)] ?_
  decide +kernel

theorem step114429 : Forces 13 101 11 [1,3,0,8,0,10,6,0,0,2,7,5] [] Required := by
  refine priced 10002 [(1667,p 0xcaa420e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step114430 : Forces 13 101 11 [1,3,0,8,0,0,6,10,0,2,7,5] [] Required := by
  refine priced 33 [(1,p 0xc98940b49c8a239482c518828c2),(2,p 0xc94940949c89e314824418820c2),(4,p 0xa4a479629481c318818c2),(5,p 0x1a294a)] ?_
  decide +kernel

theorem step114431 : Forces 13 101 11 [1,3,0,8,0,0,6,0,10,2,7,5] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step61623 : Forces 13 101 10 [1,3,0,8,0,0,6,0,0,2,7,5] [] Required := by
  refine splitGap ?_ step114426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114427⟩, True.intro⟩, step114428⟩, step114429⟩, True.intro⟩, step114430⟩, step114431⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28954 : Forces 13 101 9 [1,3,0,8,0,0,6,0,0,2,7,5] [] Required := by
  refine advance 9 11 ?_ step61623
  decide +kernel

theorem step28955 : Forces 13 101 9 [1,3,0,0,8,0,6,0,0,2,7,5] [] Required := by
  refine priced 33 [(2,p 0x1964b41c890628f2c518828c2),(1,p 0x1744841c78e628b1c318818c2),(4,p 0x1544841c78c628b1c318818c2),(1,p 0x1084063182108),(2,p 0x2108)] ?_
  decide +kernel

theorem step28956 : Forces 13 101 9 [1,3,0,0,0,8,6,0,0,2,7,5] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step28957 : Forces 13 101 9 [1,3,0,0,0,0,6,8,0,2,7,5] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step28958 : Forces 13 101 9 [1,3,0,0,0,0,6,0,8,2,7,5] [] Required := by
  refine priced 18 [(1,p 0xc92839344f2c518828c2),(1,p 0x99283913cd24418820c2),(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step13296 : Forces 13 101 8 [1,3,0,0,0,0,6,0,0,2,7,5] [] Required := by
  refine splitGap ?_ step28952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28953⟩, step28954⟩, step28955⟩, step28956⟩, True.intro⟩, step28957⟩, step28958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6254 : Forces 13 101 7 [1,3,0,0,0,0,6,0,0,2,0,5] [] Required := by
  refine splitGap ?_ step13289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13290⟩, step13291⟩, step13292⟩, step13293⟩, True.intro⟩, step13294⟩, step13295⟩, True.intro⟩, step13296⟩, True.intro⟩
  decide +kernel

theorem step13297 : Forces 13 101 8 [1,3,0,0,0,0,0,6,0,2,0,5] [7] Required := by
  refine priced 18 [(1,p 0x19316a3262504d344f2c518828c2),(1,p 0x19316a324a504d13cd24418820c2),(1,p 0x19316a264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step13298 : Forces 13 101 8 [1,3,7,0,0,0,0,6,0,2,0,5] [] Required := by
  refine priced 10002 [(278,p 0xc98b51931282a8a268a41852082902),(1389,p 0xc98b51529282289a58841842082102),(555,p 0xc98b51525282289a2108)] ?_
  decide +kernel

theorem step13299 : Forces 13 101 8 [1,3,0,7,0,0,0,6,0,2,0,5] [] Required := by
  refine priced 10000 [(667,p 0xc98b51931282a8a239482c518828c2),(666,p 0xc98b51729282289e314824418820c2),(667,p 0x172d6a1e318c)] ?_
  decide +kernel

theorem step28959 : Forces 13 101 9 [1,3,0,0,7,0,0,6,0,2,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step28960 : Forces 13 101 9 [1,3,8,0,7,0,0,6,0,2,0,5] [] Required := by
  refine priced 9 [(1,p 0x64c5a8c96941544831468a41852082902),(1,p 0x172d6a1e318c)] ?_
  decide +kernel

theorem step28961 : Forces 13 101 9 [1,3,0,8,7,0,0,6,0,2,0,5] [] Required := by
  refine priced 9998 [(148,p 0x64c5a8c9894174c8314418834618830c2),(98,p 0x64c5a8c9894154c8314418834618830c2),(148,p 0x64c5a8c9894154c8314418834518828c2),(197,p 0x64c5a8c989415448314418834518828c2),(49,p 0x64c5a8c969415448314418834518828c2),(148,p 0x64c5a8c96941544831441882c518828c2),(197,p 0x64c5a8c96941544831431882c518828c2)] ?_
  decide +kernel

theorem step61624 : Forces 13 101 10 [1,3,0,0,7,8,0,6,0,2,0,5] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step61625 : Forces 13 101 10 [1,3,9,0,7,8,0,6,0,2,0,5] [] Required := by
  refine priced 33 [(1,p 0x3262d464c4a0a94730839478c41862083102),(1,p 0x3262d464c4a0a90730839468c41862082902),(1,p 0x3262d45ca4a0890730739468841842082102),(3,p 0x64c5a852524473982108)] ?_
  decide +kernel

theorem step61626 : Forces 13 101 10 [1,3,0,9,7,8,0,6,0,2,0,5] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step61627 : Forces 13 101 10 [1,3,0,0,7,8,9,6,0,2,0,5] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step61628 : Forces 13 101 10 [1,3,0,0,7,8,0,6,9,2,0,5] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step114432 : Forces 13 101 11 [1,3,0,0,7,8,0,6,0,2,9,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step114433 : Forces 13 101 11 [1,3,10,0,7,8,0,6,0,2,9,5] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step114434 : Forces 13 101 11 [1,3,0,10,7,8,0,6,0,2,9,5] [] Required := by
  refine priced 12 [(1,p 0x64c4a0b92730839441c834618830c2)] ?_
  decide +kernel

theorem step114435 : Forces 13 101 11 [1,3,0,0,7,8,10,6,0,2,9,5] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step114436 : Forces 13 101 11 [1,3,0,0,7,8,0,6,10,2,9,5] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step61629 : Forces 13 101 10 [1,3,0,0,7,8,0,6,0,2,9,5] [] Required := by
  refine splitGap ?_ step114432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114433⟩, step114434⟩, True.intro⟩, True.intro⟩, step114435⟩, True.intro⟩, step114436⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28962 : Forces 13 101 9 [1,3,0,0,7,8,0,6,0,2,0,5] [] Required := by
  refine splitGap ?_ step61624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61625⟩, step61626⟩, True.intro⟩, True.intro⟩, step61627⟩, True.intro⟩, step61628⟩, True.intro⟩, step61629⟩, True.intro⟩
  decide +kernel

theorem step28963 : Forces 13 101 9 [1,3,0,0,7,0,8,6,0,2,0,5] [] Required := by
  refine priced 10002 [(208,p 0x64c5a8c98940b49c990628f2c518828c2),(695,p 0x64c5a8c96940a49c890628f2c518828c2),(347,p 0xc98b50a4a488e628b1c318818c2),(278,p 0xc98b50a4a478c62891c318818c2)] ?_
  decide +kernel

theorem step28964 : Forces 13 101 9 [1,3,0,0,7,0,0,6,8,2,0,5] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f2c518828c2),(1,p 0x3262d431692688e628d24418820c2),(1,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step28965 : Forces 13 101 9 [1,3,0,0,7,0,0,6,0,2,8,5] [] Required := by
  refine priced 9999 [(833,p 0x1931282a890628f2c518828c2),(834,p 0x29292278c628b1c318818c2)] ?_
  decide +kernel

theorem step13300 : Forces 13 101 8 [1,3,0,0,7,0,0,6,0,2,0,5] [] Required := by
  refine splitGap ?_ step28959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28960⟩, step28961⟩, True.intro⟩, step28962⟩, step28963⟩, True.intro⟩, step28964⟩, True.intro⟩, step28965⟩, True.intro⟩
  decide +kernel

theorem step28966 : Forces 13 101 9 [1,3,0,0,0,7,0,6,0,2,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step28967 : Forces 13 101 9 [1,3,8,0,0,7,0,6,0,2,0,5] [] Required := by
  refine priced 8 [(1,p 0x64c5a8a94941120e61a58841842082102),(1,p 0x19316a2a52504483986962106)] ?_
  decide +kernel

theorem step28968 : Forces 13 101 9 [1,3,0,8,0,7,0,6,0,2,0,5] [] Required := by
  refine priced 9999 [(270,p 0x64c5a8c98941728e622414834618830c2),(271,p 0x64c5a8c96941520e62239482c418820c2),(810,p 0x64c5a8b94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step61630 : Forces 13 101 10 [1,3,0,0,8,7,0,6,0,2,0,5] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step61631 : Forces 13 101 10 [1,3,9,0,8,7,0,6,0,2,0,5] [] Required := by
  refine priced 33 [(1,p 0x3262d464c4a0a94730839478c41862083102),(1,p 0x3262d464c4a0a90730839468c41862082902),(1,p 0x3262d45ca4a0890730739468841842082102),(3,p 0x64c5a852524473982108)] ?_
  decide +kernel

theorem step61632 : Forces 13 101 10 [1,3,0,9,8,7,0,6,0,2,0,5] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step61633 : Forces 13 101 10 [1,3,0,0,8,7,9,6,0,2,0,5] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step61634 : Forces 13 101 10 [1,3,0,0,8,7,0,6,9,2,0,5] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step114437 : Forces 13 101 11 [1,3,0,0,8,7,0,6,0,2,9,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step114438 : Forces 13 101 11 [1,3,10,0,8,7,0,6,0,2,9,5] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step114439 : Forces 13 101 11 [1,3,0,10,8,7,0,6,0,2,9,5] [] Required := by
  refine priced 12 [(1,p 0x64c4a0b92730839441c834618830c2)] ?_
  decide +kernel

theorem step114440 : Forces 13 101 11 [1,3,0,0,8,7,10,6,0,2,9,5] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step114441 : Forces 13 101 11 [1,3,0,0,8,7,0,6,10,2,9,5] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step61635 : Forces 13 101 10 [1,3,0,0,8,7,0,6,0,2,9,5] [] Required := by
  refine splitGap ?_ step114437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114438⟩, step114439⟩, True.intro⟩, True.intro⟩, step114440⟩, True.intro⟩, step114441⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28969 : Forces 13 101 9 [1,3,0,0,8,7,0,6,0,2,0,5] [] Required := by
  refine splitGap ?_ step61630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61631⟩, step61632⟩, True.intro⟩, True.intro⟩, step61633⟩, True.intro⟩, step61634⟩, True.intro⟩, step61635⟩, True.intro⟩
  decide +kernel

theorem step28970 : Forces 13 101 9 [1,3,0,0,0,7,8,6,0,2,0,5] [] Required := by
  refine priced 10002 [(233,p 0x64c5a8c98940b49c524c45134518828c2),(232,p 0x3262d464b4a0524e44f24418820c2),(698,p 0x19316a2e52503cd24418820c2),(697,p 0x64c5a8525234b1c318818c2)] ?_
  decide +kernel

theorem step28971 : Forces 13 101 9 [1,3,0,0,0,7,0,6,8,2,0,5] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step61636 : Forces 13 101 10 [1,3,0,0,0,7,0,6,0,2,8,5] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step61637 : Forces 13 101 10 [1,3,9,0,0,7,0,6,0,2,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step182637 : Forces 13 101 12 [1,3,0,9,0,7,0,6,0,2,8,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step182638 : Forces 13 101 12 [1,3,11,9,0,7,0,6,0,2,8,5] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step270406 : Forces 13 101 13 [1,3,0,9,11,7,0,6,0,2,8,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step270407 : Forces 13 101 13 [1,3,12,9,11,7,0,6,0,2,8,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step270408 : Forces 13 101 13 [1,3,0,9,11,7,12,6,0,2,8,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step270409 : Forces 13 101 13 [1,3,0,9,11,7,0,6,12,2,8,5] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step182639 : Forces 13 101 12 [1,3,0,9,11,7,0,6,0,2,8,5] [] Required := by
  refine splitGap ?_ step270406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270407⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270408⟩, True.intro⟩, step270409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182640 : Forces 13 101 12 [1,3,0,9,0,7,11,6,0,2,8,5] [] Required := by
  refine priced 10002 [(357,p 0x64c4a05a4e292622414834518828c2),(1072,p 0x1729281e314824418820c2)] ?_
  decide +kernel

theorem step182641 : Forces 13 101 12 [1,3,0,9,0,7,0,6,11,2,8,5] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step114442 : Forces 13 101 11 [1,3,0,9,0,7,0,6,0,2,8,5] [] Required := by
  refine splitGap ?_ step182637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182638⟩, True.intro⟩, step182639⟩, True.intro⟩, step182640⟩, True.intro⟩, step182641⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61638 : Forces 13 101 10 [1,3,0,9,0,7,0,6,0,2,8,5] [] Required := by
  refine advance 9 11 ?_ step114442
  decide +kernel

theorem step182642 : Forces 13 101 12 [1,3,0,0,9,7,0,6,0,2,8,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step182643 : Forces 13 101 12 [1,3,11,0,9,7,0,6,0,2,8,5] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step270410 : Forces 13 101 13 [1,3,0,11,9,7,0,6,0,2,8,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step270411 : Forces 13 101 13 [1,3,12,11,9,7,0,6,0,2,8,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step408947 : Forces 13 101 15 [1,3,0,11,9,7,12,6,0,2,8,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step408948 : Forces 13 101 15 [1,3,14,11,9,7,12,6,0,2,8,5] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step408949 : Forces 13 101 15 [1,3,0,11,9,7,12,6,14,2,8,5] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step358923 : Forces 13 101 14 [1,3,0,11,9,7,12,6,0,2,8,5] [] Required := by
  refine splitGap ?_ step408947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408948⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408949⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270412 : Forces 13 101 13 [1,3,0,11,9,7,12,6,0,2,8,5] [] Required := by
  refine advance 10 12 ?_ step358923
  decide +kernel

theorem step270413 : Forces 13 101 13 [1,3,0,11,9,7,0,6,12,2,8,5] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step182644 : Forces 13 101 12 [1,3,0,11,9,7,0,6,0,2,8,5] [] Required := by
  refine splitGap ?_ step270410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270411⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270412⟩, True.intro⟩, step270413⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270414 : Forces 13 101 13 [1,3,0,0,9,7,11,6,0,2,8,5] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step270415 : Forces 13 101 13 [1,3,12,0,9,7,11,6,0,2,8,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step408950 : Forces 13 101 15 [1,3,0,12,9,7,11,6,0,2,8,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step408951 : Forces 13 101 15 [1,3,14,12,9,7,11,6,0,2,8,5] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step408952 : Forces 13 101 15 [1,3,0,12,9,7,11,6,14,2,8,5] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step358924 : Forces 13 101 14 [1,3,0,12,9,7,11,6,0,2,8,5] [] Required := by
  refine splitGap ?_ step408950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408951⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270416 : Forces 13 101 13 [1,3,0,12,9,7,11,6,0,2,8,5] [] Required := by
  refine advance 10 12 ?_ step358924
  decide +kernel

theorem step270417 : Forces 13 101 13 [1,3,0,0,9,7,11,6,12,2,8,5] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step182645 : Forces 13 101 12 [1,3,0,0,9,7,11,6,0,2,8,5] [] Required := by
  refine splitGap ?_ step270414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270415⟩, step270416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270417⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182646 : Forces 13 101 12 [1,3,0,0,9,7,0,6,11,2,8,5] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step114443 : Forces 13 101 11 [1,3,0,0,9,7,0,6,0,2,8,5] [] Required := by
  refine splitGap ?_ step182642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182643⟩, step182644⟩, True.intro⟩, True.intro⟩, step182645⟩, True.intro⟩, step182646⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61639 : Forces 13 101 10 [1,3,0,0,9,7,0,6,0,2,8,5] [] Required := by
  refine advance 9 11 ?_ step114443
  decide +kernel

theorem step61640 : Forces 13 101 10 [1,3,0,0,0,7,9,6,0,2,8,5] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step61641 : Forces 13 101 10 [1,3,0,0,0,7,0,6,9,2,8,5] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step28972 : Forces 13 101 9 [1,3,0,0,0,7,0,6,0,2,8,5] [] Required := by
  refine splitGap ?_ step61636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61637⟩, step61638⟩, step61639⟩, True.intro⟩, step61640⟩, True.intro⟩, step61641⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13301 : Forces 13 101 8 [1,3,0,0,0,7,0,6,0,2,0,5] [] Required := by
  refine splitGap ?_ step28966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28967⟩, step28968⟩, step28969⟩, True.intro⟩, step28970⟩, True.intro⟩, step28971⟩, True.intro⟩, step28972⟩, True.intro⟩
  decide +kernel

theorem step28973 : Forces 13 101 9 [1,3,0,0,0,0,7,6,0,2,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step28974 : Forces 13 101 9 [1,3,8,0,0,0,7,6,0,2,0,5] [] Required := by
  refine priced 20 [(1,p 0x64c5a8c98940a49c8a268a41852082902),(2,p 0x64c5a8a94940949c8a258841842082102),(1,p 0x64c5a86962108)] ?_
  decide +kernel

theorem step28975 : Forces 13 101 9 [1,3,0,8,0,0,7,6,0,2,0,5] [] Required := by
  refine priced 9999 [(192,p 0x64c5a8c98940b49caa2414834518828c2),(385,p 0x64c5a8c96940a49c8a239482c518828c2),(192,p 0x64c5a8b94940949c89e314824418820c2),(577,p 0x3262d45ca4a089e314824418820c2)] ?_
  decide +kernel

theorem step28976 : Forces 13 101 9 [1,3,0,0,8,0,7,6,0,2,0,5] [] Required := by
  refine priced 10002 [(208,p 0x64c5a8c98940b49c990628f2c518828c2),(695,p 0x64c5a8c96940a49c890628f2c518828c2),(347,p 0xc98b50a4a488e628b1c318818c2),(278,p 0xc98b50a4a478c62891c318818c2)] ?_
  decide +kernel

theorem step28977 : Forces 13 101 9 [1,3,0,0,0,8,7,6,0,2,0,5] [] Required := by
  refine priced 10002 [(233,p 0x64c5a8c98940b49c524c45134518828c2),(232,p 0x3262d464b4a0524e44f24418820c2),(698,p 0x19316a2e52503cd24418820c2),(697,p 0x64c5a8525234b1c318818c2)] ?_
  decide +kernel

theorem step28978 : Forces 13 101 9 [1,3,0,0,0,0,7,6,8,2,0,5] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step28979 : Forces 13 101 9 [1,3,0,0,0,0,7,6,0,2,8,5] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step13302 : Forces 13 101 8 [1,3,0,0,0,0,7,6,0,2,0,5] [] Required := by
  refine splitGap ?_ step28973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28974⟩, step28975⟩, step28976⟩, step28977⟩, True.intro⟩, True.intro⟩, step28978⟩, True.intro⟩, step28979⟩, True.intro⟩
  decide +kernel

theorem step13303 : Forces 13 101 8 [1,3,0,0,0,0,0,6,7,2,0,5] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d344f2c518828c2),(1,p 0x64c5a862d24d13cd24418820c2),(1,p 0x3262d444f34b1c318818c2)] ?_
  decide +kernel

theorem step28980 : Forces 13 101 9 [1,3,0,0,0,0,0,6,0,2,7,5] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step28981 : Forces 13 101 9 [1,3,8,0,0,0,0,6,0,2,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step28982 : Forces 13 101 9 [1,3,0,8,0,0,0,6,0,2,7,5] [] Required := by
  refine priced 10002 [(336,p 0x1931282a8a239482c518828c2),(84,p 0x192d282a89e31482c418820c2),(336,p 0x192d282289e31482c418820c2),(84,p 0x192d282289e314824418820c2),(589,p 0x1729282289a294824418820c2),(1932,p 0x79a294a)] ?_
  decide +kernel

theorem step28983 : Forces 13 101 9 [1,3,0,0,8,0,0,6,0,2,7,5] [] Required := by
  refine priced 9999 [(833,p 0x1931282a890628f2c518828c2),(834,p 0x29292278c628b1c318818c2),(833,p 0x318c)] ?_
  decide +kernel

theorem step114444 : Forces 13 101 11 [1,3,0,0,0,8,0,6,0,2,7,5] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step114445 : Forces 13 101 11 [1,3,10,0,0,8,0,6,0,2,7,5] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step114446 : Forces 13 101 11 [1,3,0,10,0,8,0,6,0,2,7,5] [] Required := by
  refine priced 10002 [(833,p 0xc96941120e61e314824418820c2),(834,p 0xb94941120e61a314824418820c2),(2500,p 0x739c294a)] ?_
  decide +kernel

theorem step182647 : Forces 13 101 12 [1,3,0,0,10,8,0,6,0,2,7,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step182648 : Forces 13 101 12 [1,3,11,0,10,8,0,6,0,2,7,5] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step358925 : Forces 13 101 14 [1,3,0,11,10,8,0,6,0,2,7,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step358926 : Forces 13 101 14 [1,3,13,11,10,8,0,6,0,2,7,5] [] Required := by
  refine priced 6 [(1,p 0x32525044839839ca)] ?_
  decide +kernel

theorem step358927 : Forces 13 101 14 [1,3,0,11,10,8,13,6,0,2,7,5] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step358928 : Forces 13 101 14 [1,3,0,11,10,8,0,6,13,2,7,5] [] Required := by
  refine collision 3 5 7 10 21 ?_
  decide +kernel

theorem step270418 : Forces 13 101 13 [1,3,0,11,10,8,0,6,0,2,7,5] [] Required := by
  refine splitGap ?_ step358925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358926⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358927⟩, True.intro⟩, step358928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182649 : Forces 13 101 12 [1,3,0,11,10,8,0,6,0,2,7,5] [] Required := by
  refine advance 10 12 ?_ step270418
  decide +kernel

theorem step182650 : Forces 13 101 12 [1,3,0,0,10,8,11,6,0,2,7,5] [] Required := by
  refine priced 10000 [(1111,p 0xb94940b1c318818c2),(2222,p 0x1494891c318818c2),(5556,p 0x2108)] ?_
  decide +kernel

theorem step182651 : Forces 13 101 12 [1,3,0,0,10,8,0,6,11,2,7,5] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step114447 : Forces 13 101 11 [1,3,0,0,10,8,0,6,0,2,7,5] [] Required := by
  refine splitGap ?_ step182647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182648⟩, step182649⟩, True.intro⟩, True.intro⟩, step182650⟩, True.intro⟩, step182651⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114448 : Forces 13 101 11 [1,3,0,0,0,8,10,6,0,2,7,5] [] Required := by
  refine priced 10001 [(1429,p 0x2e525034b24318818c2),(1428,p 0x52523491c318818c2),(2857,p 0x162108)] ?_
  decide +kernel

theorem step114449 : Forces 13 101 11 [1,3,0,0,0,8,0,6,10,2,7,5] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step61642 : Forces 13 101 10 [1,3,0,0,0,8,0,6,0,2,7,5] [] Required := by
  refine splitGap ?_ step114444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114445⟩, step114446⟩, step114447⟩, True.intro⟩, step114448⟩, True.intro⟩, step114449⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28984 : Forces 13 101 9 [1,3,0,0,0,8,0,6,0,2,7,5] [] Required := by
  refine advance 9 11 ?_ step61642
  decide +kernel

theorem step28985 : Forces 13 101 9 [1,3,0,0,0,0,8,6,0,2,7,5] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step28986 : Forces 13 101 9 [1,3,0,0,0,0,0,6,8,2,7,5] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step13304 : Forces 13 101 8 [1,3,0,0,0,0,0,6,0,2,7,5] [] Required := by
  refine splitGap ?_ step28980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28981⟩, step28982⟩, step28983⟩, step28984⟩, step28985⟩, True.intro⟩, step28986⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6255 : Forces 13 101 7 [1,3,0,0,0,0,0,6,0,2,0,5] [] Required := by
  refine splitGap ?_ step13297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13298⟩, step13299⟩, step13300⟩, step13301⟩, step13302⟩, True.intro⟩, step13303⟩, True.intro⟩, step13304⟩, True.intro⟩
  decide +kernel

theorem step6256 : Forces 13 101 7 [1,3,0,0,0,0,0,0,6,2,0,5] [] Required := by
  refine priced 9999 [(61,p 0x19316a18b49965754f34618830c2),(122,p 0x19316a18b4995d54cf34618830c2),(61,p 0x19316a18b4995d54cf34518828c2),(1036,p 0x19316a18b4954cf3cd24418820c2),(244,p 0x19316a18b4954cf3cb24318818c2),(244,p 0x79a294a)] ?_
  decide +kernel

theorem step6257 : Forces 13 101 7 [1,3,0,0,0,0,0,0,0,2,6,5] [] Required := by
  refine priced 10000 [(833,p 0x6554513cd24418820c2),(834,p 0x5d344f34b1c318818c2),(833,p 0x55144d2cb1c318818c2),(1667,p 0x89e6962108)] ?_
  decide +kernel

theorem step160 : Forces 13 101 4 [1,0,3,0,0,0,0,0,0,2,0,0] [] Required := by
  refine priced 10000 [(48,p 0xcb262d46595d54d120831a3082),(104,p 0xcb262d46595d54cf1c831a3082),(48,p 0xcb262d46595d544f1c831a3082),(19,p 0xcb262d46595d144f1c83162882),(200,p 0xcb262d46595d144d1883162882),(200,p 0xcb262d465955144d1883162882),(19,p 0xcb262d465755144d1883162882),(19,p 0xcb262d46574513cd1483162882),(57,p 0xcb262d46574513cb1483122082),(38,p 0xcb262d46554513cb1483122082),(19,p 0xcb262d455545134b1483122082),(915,p 0xcb262d455144f34910830e1882)] ?_
  decide +kernel

end Pure13L101
