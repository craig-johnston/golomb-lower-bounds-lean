import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22445 : Forces 13 101 9 [1,2,0,7,0,0,6,0,0,4,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step22446 : Forces 13 101 9 [1,2,8,7,0,0,6,0,0,4,0,5] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4d11ca40a51852882942),(1,p 0xc98b5194c941c89e3148),(1,p 0xc98b5134c841c79a2948)] ?_
  decide +kernel

theorem step22447 : Forces 13 101 9 [1,2,0,7,8,0,6,0,0,4,0,5] [] Required := by
  refine priced 10003 [(167,p 0x64c5a8cb2620e54931441883c718838c2),(333,p 0x64c5a8cb2520e4c831439882c518828c2),(167,p 0x64c5a8caa520e44831439882c518828c2),(333,p 0x64c5a8caa4a0e44831439882c518828c2)] ?_
  decide +kernel

theorem step50447 : Forces 13 101 10 [1,2,0,7,0,8,6,0,0,4,0,5] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step50448 : Forces 13 101 10 [1,2,9,7,0,8,6,0,0,4,0,5] [] Required := by
  refine priced 10000 [(48,p 0x3262d46592d0714831320a41051862883142),(104,p 0x3262d46592d071483131ca40e51862883142),(48,p 0x3262d46592d071483111ca40e51862883142),(19,p 0x3262d46592d071083111ca40e51852882942),(200,p 0x3262d46592d0710831118a40c51852882942),(200,p 0x3262d4659290710831118a40c51852882942),(19,p 0x3262d4657290710831118a40c51852882942),(19,p 0x3262d4657210710830f18a40a51852882942),(57,p 0xc98b5195c841c420c3c52902946),(38,p 0xc98b51954841c420c3c52902946),(19,p 0xc98b51554841c420c3452902946),(915,p 0xc98b51544841c314a)] ?_
  decide +kernel

theorem step50449 : Forces 13 101 10 [1,2,0,7,9,8,6,0,0,4,0,5] [] Required := by
  refine priced 10004 [(455,p 0x3262d4659290712830841442082c518828c2),(227,p 0xc98b51954941c420c2c518820c2),(227,p 0xc98b51954941c420c24418820c2),(455,p 0xc98b5174c841c420c24418820c2),(1363,p 0x5ad6)] ?_
  decide +kernel

theorem step50450 : Forces 13 101 10 [1,2,0,7,0,8,6,9,0,4,0,5] [] Required := by
  refine priced 10005 [(455,p 0x3262d464c4a05a4e292622414834518828c2),(454,p 0x19316a2e525025271e314824418820c2),(455,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step50451 : Forces 13 101 10 [1,2,0,7,0,8,6,0,9,4,0,5] [] Required := by
  refine priced 10002 [(833,p 0x3262d431692a520e21061e394824418820c2),(834,p 0x3262d43169264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step50452 : Forces 13 101 10 [1,2,0,7,0,8,6,0,0,4,9,5] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step22448 : Forces 13 101 9 [1,2,0,7,0,8,6,0,0,4,0,5] [] Required := by
  refine splitGap ?_ step50447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50448⟩, True.intro⟩, step50449⟩, True.intro⟩, True.intro⟩, step50450⟩, step50451⟩, True.intro⟩, step50452⟩, True.intro⟩
  decide +kernel

theorem step50453 : Forces 13 101 10 [1,2,0,7,0,0,6,8,0,4,0,5] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step50454 : Forces 13 101 10 [1,2,9,7,0,0,6,8,0,4,0,5] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e55320a41051862883142),(104,p 0x3262d464c4a05a4e5531ca40e51862883142),(48,p 0x3262d464c4a05a4e5511ca40e51862883142),(19,p 0x3262d464c4a05a4e4511ca40e51852882942),(200,p 0x3262d464c4a05a4e45118a40c51852882942),(200,p 0x3262d464c4a0524e45118a40c51852882942),(19,p 0x3262d464b4a0524e45118a40c51852882942),(19,p 0x19316a325a5044f18a40a51852882942),(57,p 0x64c5a8c9694113c52902946),(38,p 0x64c5a8c9494113c52902946),(19,p 0x64c5a8a9494113452902946),(915,p 0x3262d429291e314a)] ?_
  decide +kernel

theorem step50455 : Forces 13 101 10 [1,2,0,7,9,0,6,8,0,4,0,5] [] Required := by
  refine priced 10001 [(556,p 0x3262d464c4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step50456 : Forces 13 101 10 [1,2,0,7,0,9,6,8,0,4,0,5] [] Required := by
  refine priced 10005 [(455,p 0x3262d464c4a05a4e292622414834518828c2),(454,p 0x19316a2e525025271e314824418820c2),(455,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step50457 : Forces 13 101 10 [1,2,0,7,0,0,6,8,9,4,0,5] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step50458 : Forces 13 101 10 [1,2,0,7,0,0,6,8,0,4,9,5] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step22449 : Forces 13 101 9 [1,2,0,7,0,0,6,8,0,4,0,5] [] Required := by
  refine splitGap ?_ step50453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50454⟩, True.intro⟩, step50455⟩, step50456⟩, True.intro⟩, True.intro⟩, step50457⟩, True.intro⟩, step50458⟩, True.intro⟩
  decide +kernel

theorem step22450 : Forces 13 101 9 [1,2,0,7,0,0,6,0,8,4,0,5] [] Required := by
  refine priced 10001 [(556,p 0x64c5a862d264b41c99e39482c518828c2),(555,p 0x64c5a862d254a41c89e39482c518828c2)] ?_
  decide +kernel

theorem step50459 : Forces 13 101 10 [1,2,0,7,0,0,6,0,0,4,8,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step50460 : Forces 13 101 10 [1,2,9,7,0,0,6,0,0,4,8,5] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step50461 : Forces 13 101 10 [1,2,0,7,9,0,6,0,0,4,8,5] [] Required := by
  refine priced 9 [(1,p 0xcae520e44831439882c518828c2)] ?_
  decide +kernel

theorem step101105 : Forces 13 101 11 [1,2,0,7,0,9,6,0,0,4,8,5] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step101106 : Forces 13 101 11 [1,2,10,7,0,9,6,0,0,4,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step101107 : Forces 13 101 11 [1,2,0,7,10,9,6,0,0,4,8,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step165969 : Forces 13 101 12 [1,2,0,7,0,9,6,10,0,4,8,5] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step165970 : Forces 13 101 12 [1,2,11,7,0,9,6,10,0,4,8,5] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step404046 : Forces 13 101 15 [1,2,0,7,11,9,6,10,0,4,8,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404047 : Forces 13 101 15 [1,2,14,7,11,9,6,10,0,4,8,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404048 : Forces 13 101 15 [1,2,0,7,11,9,6,10,14,4,8,5] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step349197 : Forces 13 101 14 [1,2,0,7,11,9,6,10,0,4,8,5] [] Required := by
  refine splitGap ?_ step404046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253312 : Forces 13 101 13 [1,2,0,7,11,9,6,10,0,4,8,5] [] Required := by
  refine advance 10 12 ?_ step349197
  decide +kernel

theorem step165971 : Forces 13 101 12 [1,2,0,7,11,9,6,10,0,4,8,5] [] Required := by
  refine advance 9 11 ?_ step253312
  decide +kernel

theorem step165972 : Forces 13 101 12 [1,2,0,7,0,9,6,10,11,4,8,5] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step101108 : Forces 13 101 11 [1,2,0,7,0,9,6,10,0,4,8,5] [] Required := by
  refine splitGap ?_ step165969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165970⟩, True.intro⟩, step165971⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165972⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101109 : Forces 13 101 11 [1,2,0,7,0,9,6,0,10,4,8,5] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step50462 : Forces 13 101 10 [1,2,0,7,0,9,6,0,0,4,8,5] [] Required := by
  refine splitGap ?_ step101105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101106⟩, True.intro⟩, step101107⟩, True.intro⟩, True.intro⟩, step101108⟩, step101109⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101110 : Forces 13 101 11 [1,2,0,7,0,0,6,9,0,4,8,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step101111 : Forces 13 101 11 [1,2,10,7,0,0,6,9,0,4,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step101112 : Forces 13 101 11 [1,2,0,7,10,0,6,9,0,4,8,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step165973 : Forces 13 101 12 [1,2,0,7,0,10,6,9,0,4,8,5] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step165974 : Forces 13 101 12 [1,2,11,7,0,10,6,9,0,4,8,5] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step404049 : Forces 13 101 15 [1,2,0,7,11,10,6,9,0,4,8,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404050 : Forces 13 101 15 [1,2,14,7,11,10,6,9,0,4,8,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404051 : Forces 13 101 15 [1,2,0,7,11,10,6,9,14,4,8,5] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step349198 : Forces 13 101 14 [1,2,0,7,11,10,6,9,0,4,8,5] [] Required := by
  refine splitGap ?_ step404049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404051⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253313 : Forces 13 101 13 [1,2,0,7,11,10,6,9,0,4,8,5] [] Required := by
  refine advance 10 12 ?_ step349198
  decide +kernel

theorem step165975 : Forces 13 101 12 [1,2,0,7,11,10,6,9,0,4,8,5] [] Required := by
  refine advance 9 11 ?_ step253313
  decide +kernel

theorem step165976 : Forces 13 101 12 [1,2,0,7,0,10,6,9,11,4,8,5] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step101113 : Forces 13 101 11 [1,2,0,7,0,10,6,9,0,4,8,5] [] Required := by
  refine splitGap ?_ step165973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165974⟩, True.intro⟩, step165975⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165976⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101114 : Forces 13 101 11 [1,2,0,7,0,0,6,9,10,4,8,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step50463 : Forces 13 101 10 [1,2,0,7,0,0,6,9,0,4,8,5] [] Required := by
  refine splitGap ?_ step101110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101111⟩, True.intro⟩, step101112⟩, step101113⟩, True.intro⟩, True.intro⟩, step101114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50464 : Forces 13 101 10 [1,2,0,7,0,0,6,0,9,4,8,5] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step22451 : Forces 13 101 9 [1,2,0,7,0,0,6,0,0,4,8,5] [] Required := by
  refine splitGap ?_ step50459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50460⟩, True.intro⟩, step50461⟩, step50462⟩, True.intro⟩, step50463⟩, step50464⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10519 : Forces 13 101 8 [1,2,0,7,0,0,6,0,0,4,0,5] [] Required := by
  refine splitGap ?_ step22445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22446⟩, True.intro⟩, step22447⟩, step22448⟩, True.intro⟩, step22449⟩, step22450⟩, True.intro⟩, step22451⟩, True.intro⟩
  decide +kernel

theorem step22452 : Forces 13 101 9 [1,2,0,0,7,0,6,0,0,4,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step22453 : Forces 13 101 9 [1,2,8,0,7,0,6,0,0,4,0,5] [] Required := by
  refine priced 20 [(2,p 0x64c5a8caa520e44831468a41852082902),(1,p 0x64c5a8aa2420e3c63142908),(1,p 0x3262d455121071e318a)] ?_
  decide +kernel

theorem step22454 : Forces 13 101 9 [1,2,0,8,7,0,6,0,0,4,0,5] [] Required := by
  refine priced 10003 [(167,p 0x64c5a8cb2620e54931441883c718838c2),(333,p 0x64c5a8cb2520e4c831439882c518828c2),(167,p 0x64c5a8caa520e44831439882c518828c2),(333,p 0x64c5a8caa4a0e44831439882c518828c2)] ?_
  decide +kernel

theorem step22455 : Forces 13 101 9 [1,2,0,0,7,8,6,0,0,4,0,5] [] Required := by
  refine priced 10006 [(417,p 0x64c5a8cb2620e2d061482913c718838c2),(1250,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step22456 : Forces 13 101 9 [1,2,0,0,7,0,6,8,0,4,0,5] [] Required := by
  refine priced 10001 [(167,p 0x64c5a8c98940b49c990628f2c518828c2),(666,p 0x64c5a8c96940a49c890628f2c518828c2),(334,p 0x3262d45494a088e628b1c318818c2),(500,p 0xc98b50a4a478c628b1c318818c2)] ?_
  decide +kernel

theorem step22457 : Forces 13 101 9 [1,2,0,0,7,0,6,0,8,4,0,5] [] Required := by
  refine priced 10001 [(833,p 0x64c5a862d25ca41c890628f2c518828c2),(834,p 0x64c5a85ad24c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step50465 : Forces 13 101 10 [1,2,0,0,7,0,6,0,0,4,8,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step50466 : Forces 13 101 10 [1,2,9,0,7,0,6,0,0,4,8,5] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step50467 : Forces 13 101 10 [1,2,0,9,7,0,6,0,0,4,8,5] [] Required := by
  refine priced 10000 [(476,p 0xcae520e4c831439882c518828c2),(476,p 0xcae520e44831439882c518828c2),(477,p 0x55121071e398a1c318818c2)] ?_
  decide +kernel

theorem step50468 : Forces 13 101 10 [1,2,0,0,7,9,6,0,0,4,8,5] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(1667,p 0x1544841c2908)] ?_
  decide +kernel

theorem step101115 : Forces 13 101 11 [1,2,0,0,7,0,6,9,0,4,8,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step101116 : Forces 13 101 11 [1,2,10,0,7,0,6,9,0,4,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step101117 : Forces 13 101 11 [1,2,0,10,7,0,6,9,0,4,8,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step101118 : Forces 13 101 11 [1,2,0,0,7,10,6,9,0,4,8,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step101119 : Forces 13 101 11 [1,2,0,0,7,0,6,9,10,4,8,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step50469 : Forces 13 101 10 [1,2,0,0,7,0,6,9,0,4,8,5] [] Required := by
  refine splitGap ?_ step101115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101116⟩, step101117⟩, True.intro⟩, step101118⟩, True.intro⟩, True.intro⟩, step101119⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50470 : Forces 13 101 10 [1,2,0,0,7,0,6,0,9,4,8,5] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step22458 : Forces 13 101 9 [1,2,0,0,7,0,6,0,0,4,8,5] [] Required := by
  refine splitGap ?_ step50465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50466⟩, step50467⟩, True.intro⟩, step50468⟩, True.intro⟩, step50469⟩, step50470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10520 : Forces 13 101 8 [1,2,0,0,7,0,6,0,0,4,0,5] [] Required := by
  refine splitGap ?_ step22452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22453⟩, step22454⟩, True.intro⟩, step22455⟩, True.intro⟩, step22456⟩, step22457⟩, True.intro⟩, step22458⟩, True.intro⟩
  decide +kernel

theorem step22459 : Forces 13 101 9 [1,2,0,0,0,7,6,0,0,4,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step22460 : Forces 13 101 9 [1,2,8,0,0,7,6,0,0,4,0,5] [] Required := by
  refine priced 10001 [(275,p 0x64c5a8cae520e29062278e41862083102),(92,p 0x64c5a8caa4a0e21061e68841842082102),(321,p 0x64c5a8caa4a0e21061e58841842082102),(92,p 0x64c5a8ca64a0e21061e58841842082102),(504,p 0x64c5a8aa6420e21061e58841842082102),(1010,p 0x325ad455121071a2108)] ?_
  decide +kernel

theorem step50471 : Forces 13 101 10 [1,2,0,8,0,7,6,0,0,4,0,5] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step50472 : Forces 13 101 10 [1,2,9,8,0,7,6,0,0,4,0,5] [] Required := by
  refine priced 10000 [(48,p 0x3262d46592d0714831320a41051862883142),(104,p 0x3262d46592d071483131ca40e51862883142),(48,p 0x3262d46592d071483111ca40e51862883142),(19,p 0x3262d46592d071083111ca40e51852882942),(200,p 0x3262d46592d0710831118a40c51852882942),(200,p 0x3262d4659290710831118a40c51852882942),(19,p 0x3262d4657290710831118a40c51852882942),(19,p 0x3262d4657210710830f18a40a51852882942),(57,p 0xc98b5195c841c420c3c52902946),(38,p 0xc98b51954841c420c3c52902946),(19,p 0xc98b51554841c420c3452902946),(915,p 0xc98b51544841c314a)] ?_
  decide +kernel

theorem step50473 : Forces 13 101 10 [1,2,0,8,9,7,6,0,0,4,0,5] [] Required := by
  refine priced 10004 [(455,p 0x3262d4659290712830841442082c518828c2),(227,p 0xc98b51954941c420c2c518820c2),(227,p 0xc98b51954941c420c24418820c2),(455,p 0xc98b5174c841c420c24418820c2),(1363,p 0x5ad6)] ?_
  decide +kernel

theorem step50474 : Forces 13 101 10 [1,2,0,8,0,7,6,9,0,4,0,5] [] Required := by
  refine priced 10005 [(455,p 0x3262d464c4a05a4e292622414834518828c2),(454,p 0x19316a2e525025271e314824418820c2),(455,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step50475 : Forces 13 101 10 [1,2,0,8,0,7,6,0,9,4,0,5] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step50476 : Forces 13 101 10 [1,2,0,8,0,7,6,0,0,4,9,5] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step22461 : Forces 13 101 9 [1,2,0,8,0,7,6,0,0,4,0,5] [] Required := by
  refine splitGap ?_ step50471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50472⟩, True.intro⟩, step50473⟩, True.intro⟩, True.intro⟩, step50474⟩, step50475⟩, True.intro⟩, step50476⟩, True.intro⟩
  decide +kernel

theorem step22462 : Forces 13 101 9 [1,2,0,0,8,7,6,0,0,4,0,5] [] Required := by
  refine priced 10006 [(417,p 0x64c5a8cb2620e2d061482913c718838c2),(1250,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step50477 : Forces 13 101 10 [1,2,0,0,0,7,6,8,0,4,0,5] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step50478 : Forces 13 101 10 [1,2,9,0,0,7,6,8,0,4,0,5] [] Required := by
  refine priced 9997 [(197,p 0x3262d464c4a0624e2d262a88e41872083902),(66,p 0x3262d464b4a0524e29262258841842082102),(1119,p 0xc98b51529281e58841842082102),(723,p 0x3262d429291a2108)] ?_
  decide +kernel

theorem step50479 : Forces 13 101 10 [1,2,0,9,0,7,6,8,0,4,0,5] [] Required := by
  refine priced 10005 [(455,p 0x3262d464c4a05a4e292622414834518828c2),(454,p 0x19316a2e525025271e314824418820c2),(455,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step50480 : Forces 13 101 10 [1,2,0,0,9,7,6,8,0,4,0,5] [] Required := by
  refine priced 10006 [(556,p 0x3262d464c4a05a4e292612929134618830c2),(1111,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step50481 : Forces 13 101 10 [1,2,0,0,0,7,6,8,9,4,0,5] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step50482 : Forces 13 101 10 [1,2,0,0,0,7,6,8,0,4,9,5] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step22463 : Forces 13 101 9 [1,2,0,0,0,7,6,8,0,4,0,5] [] Required := by
  refine splitGap ?_ step50477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50478⟩, step50479⟩, step50480⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50481⟩, True.intro⟩, step50482⟩, True.intro⟩
  decide +kernel

theorem step22464 : Forces 13 101 9 [1,2,0,0,0,7,6,0,8,4,0,5] [] Required := by
  refine priced 10004 [(167,p 0x64c5a862d264c41c5a0c5513c718838c2),(1000,p 0x64c5a862d254941c420c3cd24418820c2),(166,p 0x64c5a862d24c941c420c3cd24418820c2),(167,p 0x64c5a842103c91c318818c2),(500,p 0xb5ac294a)] ?_
  decide +kernel

theorem step22465 : Forces 13 101 9 [1,2,0,0,0,7,6,0,0,4,8,5] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step10521 : Forces 13 101 8 [1,2,0,0,0,7,6,0,0,4,0,5] [] Required := by
  refine splitGap ?_ step22459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22460⟩, step22461⟩, step22462⟩, True.intro⟩, True.intro⟩, step22463⟩, step22464⟩, True.intro⟩, step22465⟩, True.intro⟩
  decide +kernel

theorem step22466 : Forces 13 101 9 [1,2,0,0,0,0,6,7,0,4,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step22467 : Forces 13 101 9 [1,2,8,0,0,0,6,7,0,4,0,5] [] Required := by
  refine priced 10000 [(345,p 0x64c5a8b94940a49c89e68a41852082902),(689,p 0x64c5a8b94940a49c89e58841842082102),(345,p 0x64c5a8b94940949c89e58841842082102),(345,p 0xc98b50a4a479a58841842082102),(1724,p 0x2d6b1a294a)] ?_
  decide +kernel

theorem step50483 : Forces 13 101 10 [1,2,0,8,0,0,6,7,0,4,0,5] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step50484 : Forces 13 101 10 [1,2,9,8,0,0,6,7,0,4,0,5] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e55320a41051862883142),(104,p 0x3262d464c4a05a4e5531ca40e51862883142),(48,p 0x3262d464c4a05a4e5511ca40e51862883142),(19,p 0x3262d464c4a05a4e4511ca40e51852882942),(200,p 0x3262d464c4a05a4e45118a40c51852882942),(200,p 0x3262d464c4a0524e45118a40c51852882942),(19,p 0x3262d464b4a0524e45118a40c51852882942),(19,p 0x19316a325a5044f18a40a51852882942),(57,p 0x64c5a8c9694113c52902946),(38,p 0x64c5a8c9494113c52902946),(19,p 0x64c5a8a9494113452902946),(915,p 0x3262d429291e314a)] ?_
  decide +kernel

theorem step50485 : Forces 13 101 10 [1,2,0,8,9,0,6,7,0,4,0,5] [] Required := by
  refine priced 10001 [(556,p 0x3262d464c4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step50486 : Forces 13 101 10 [1,2,0,8,0,9,6,7,0,4,0,5] [] Required := by
  refine priced 10005 [(455,p 0x3262d464c4a05a4e292622414834518828c2),(454,p 0x19316a2e525025271e314824418820c2),(455,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step50487 : Forces 13 101 10 [1,2,0,8,0,0,6,7,9,4,0,5] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step50488 : Forces 13 101 10 [1,2,0,8,0,0,6,7,0,4,9,5] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step22468 : Forces 13 101 9 [1,2,0,8,0,0,6,7,0,4,0,5] [] Required := by
  refine splitGap ?_ step50483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50484⟩, True.intro⟩, step50485⟩, step50486⟩, True.intro⟩, True.intro⟩, step50487⟩, True.intro⟩, step50488⟩, True.intro⟩
  decide +kernel

theorem step50489 : Forces 13 101 10 [1,2,0,0,8,0,6,7,0,4,0,5] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step50490 : Forces 13 101 10 [1,2,9,0,8,0,6,7,0,4,0,5] [] Required := by
  refine priced 10000 [(1020,p 0x3262d464a4a0524e44831468a41852082902),(613,p 0x19316a2a4a503c63142108),(204,p 0xc96b5063182108),(816,p 0xb5ac318c)] ?_
  decide +kernel

theorem step50491 : Forces 13 101 10 [1,2,0,9,8,0,6,7,0,4,0,5] [] Required := by
  refine priced 10001 [(556,p 0x3262d464c4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step50492 : Forces 13 101 10 [1,2,0,0,8,9,6,7,0,4,0,5] [] Required := by
  refine priced 10006 [(556,p 0x3262d464c4a05a4e292612929134618830c2),(1111,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step50493 : Forces 13 101 10 [1,2,0,0,8,0,6,7,9,4,0,5] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step50494 : Forces 13 101 10 [1,2,0,0,8,0,6,7,0,4,9,5] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step22469 : Forces 13 101 9 [1,2,0,0,8,0,6,7,0,4,0,5] [] Required := by
  refine splitGap ?_ step50489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50490⟩, step50491⟩, True.intro⟩, step50492⟩, True.intro⟩, True.intro⟩, step50493⟩, True.intro⟩, step50494⟩, True.intro⟩
  decide +kernel

theorem step50495 : Forces 13 101 10 [1,2,0,0,0,8,6,7,0,4,0,5] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step50496 : Forces 13 101 10 [1,2,9,0,0,8,6,7,0,4,0,5] [] Required := by
  refine priced 9997 [(197,p 0x3262d464c4a0624e2d262a88e41872083902),(66,p 0x3262d464b4a0524e29262258841842082102),(1119,p 0xc98b51529281e58841842082102),(723,p 0x3262d429291a2108)] ?_
  decide +kernel

theorem step50497 : Forces 13 101 10 [1,2,0,9,0,8,6,7,0,4,0,5] [] Required := by
  refine priced 10005 [(455,p 0x3262d464c4a05a4e292622414834518828c2),(454,p 0x19316a2e525025271e314824418820c2),(455,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step50498 : Forces 13 101 10 [1,2,0,0,9,8,6,7,0,4,0,5] [] Required := by
  refine priced 10006 [(556,p 0x3262d464c4a05a4e292612929134618830c2),(1111,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step50499 : Forces 13 101 10 [1,2,0,0,0,8,6,7,9,4,0,5] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step50500 : Forces 13 101 10 [1,2,0,0,0,8,6,7,0,4,9,5] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step22470 : Forces 13 101 9 [1,2,0,0,0,8,6,7,0,4,0,5] [] Required := by
  refine splitGap ?_ step50495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50496⟩, step50497⟩, step50498⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50499⟩, True.intro⟩, step50500⟩, True.intro⟩
  decide +kernel

theorem step22471 : Forces 13 101 9 [1,2,0,0,0,0,6,7,8,4,0,5] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step22472 : Forces 13 101 9 [1,2,0,0,0,0,6,7,0,4,8,5] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step10522 : Forces 13 101 8 [1,2,0,0,0,0,6,7,0,4,0,5] [] Required := by
  refine splitGap ?_ step22466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22467⟩, step22468⟩, step22469⟩, step22470⟩, True.intro⟩, True.intro⟩, step22471⟩, True.intro⟩, step22472⟩, True.intro⟩
  decide +kernel

theorem step10523 : Forces 13 101 8 [1,2,0,0,0,0,6,0,7,4,0,5] [] Required := by
  refine priced 10000 [(115,p 0xc98b50c5a4b94839344f2c518828c2),(230,p 0xc98b50c5a4a94839344f2c518828c2),(115,p 0xc98b50c5a4a9483913cd2c518828c2),(115,p 0xc98b50c5a4a9483913cd24418820c2),(345,p 0xc98b50c5a4a9283913cd24418820c2),(344,p 0xc98b50c5a499283913cd24418820c2),(345,p 0xc98b50c5a4992838f3cb1c318818c2),(230,p 0xb5ac294a)] ?_
  decide +kernel

end Pure13L101
