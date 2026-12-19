import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step44654 : Forces 13 101 9 [2,1,0,0,0,5,7,0,0,6,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step44655 : Forces 13 101 9 [2,1,8,0,0,5,7,0,0,6,0,4] [] Required := by
  refine priced 10002 [(65,p 0x64c5a8cb2620e2d062a88e41872083902),(194,p 0x64c5a8cb2520e29062678c41862083102),(627,p 0x64c5a8caa4a0e21061e58841842082102),(561,p 0x64c5a8aa2420e21061e58841842082102),(432,p 0x3262d455121071e2108)] ?_
  decide +kernel

theorem step91991 : Forces 13 101 10 [2,1,0,8,0,5,7,0,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step91992 : Forces 13 101 10 [2,1,9,8,0,5,7,0,0,6,0,4] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step91993 : Forces 13 101 10 [2,1,0,8,9,5,7,0,0,6,0,4] [] Required := by
  refine priced 84 [(1,p 0x3262d4659310716830a4144a083c718838c2),(3,p 0x3262d46592d0714830941442083c718838c2),(4,p 0xc98b5194c941c420c24418820c2)] ?_
  decide +kernel

theorem step91994 : Forces 13 101 10 [2,1,0,8,0,5,7,9,0,6,0,4] [] Required := by
  refine priced 10003 [(417,p 0x3262d464c4a05a4e292622414834618830c2),(694,p 0x19316a2e525025271e314824418820c2),(139,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step91995 : Forces 13 101 10 [2,1,0,8,0,5,7,0,9,6,0,4] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step155347 : Forces 13 101 11 [2,1,0,8,0,5,7,0,0,6,9,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step155348 : Forces 13 101 11 [2,1,10,8,0,5,7,0,0,6,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step155349 : Forces 13 101 11 [2,1,0,8,10,5,7,0,0,6,9,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step237108 : Forces 13 101 12 [2,1,0,8,0,5,7,10,0,6,9,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step237109 : Forces 13 101 12 [2,1,11,8,0,5,7,10,0,6,9,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step237110 : Forces 13 101 12 [2,1,0,8,11,5,7,10,0,6,9,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step237111 : Forces 13 101 12 [2,1,0,8,0,5,7,10,11,6,9,4] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step155350 : Forces 13 101 11 [2,1,0,8,0,5,7,10,0,6,9,4] [] Required := by
  refine splitGap ?_ step237108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237109⟩, True.intro⟩, step237110⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237111⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155351 : Forces 13 101 11 [2,1,0,8,0,5,7,0,10,6,9,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step91996 : Forces 13 101 10 [2,1,0,8,0,5,7,0,0,6,9,4] [] Required := by
  refine splitGap ?_ step155347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155348⟩, True.intro⟩, step155349⟩, True.intro⟩, True.intro⟩, step155350⟩, step155351⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44656 : Forces 13 101 9 [2,1,0,8,0,5,7,0,0,6,0,4] [] Required := by
  refine splitGap ?_ step91991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91992⟩, True.intro⟩, step91993⟩, True.intro⟩, True.intro⟩, step91994⟩, step91995⟩, True.intro⟩, step91996⟩, True.intro⟩
  decide +kernel

theorem step44657 : Forces 13 101 9 [2,1,0,0,8,5,7,0,0,6,0,4] [] Required := by
  refine priced 10003 [(115,p 0x64c5a8cb2620e31061682933c718838c2),(345,p 0x64c5a8cb25a0e29061482913c718838c2),(1034,p 0x19316a2a890838b1c318818c2),(460,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step91997 : Forces 13 101 10 [2,1,0,0,0,5,7,8,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step91998 : Forces 13 101 10 [2,1,9,0,0,5,7,8,0,6,0,4] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step91999 : Forces 13 101 10 [2,1,0,9,0,5,7,8,0,6,0,4] [] Required := by
  refine priced 10002 [(833,p 0x19316a2e5250252722394824418820c2),(834,p 0x19316a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step92000 : Forces 13 101 10 [2,1,0,0,9,5,7,8,0,6,0,4] [] Required := by
  refine priced 10000 [(476,p 0x3262d464c4a05a4e292612929134618830c2),(476,p 0x64c5a8a92940d1c318818c2),(953,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step92001 : Forces 13 101 10 [2,1,0,0,0,5,7,8,9,6,0,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step92002 : Forces 13 101 10 [2,1,0,0,0,5,7,8,0,6,9,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step44658 : Forces 13 101 9 [2,1,0,0,0,5,7,8,0,6,0,4] [] Required := by
  refine splitGap ?_ step91997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91998⟩, step91999⟩, step92000⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92001⟩, True.intro⟩, step92002⟩, True.intro⟩
  decide +kernel

theorem step44659 : Forces 13 101 9 [2,1,0,0,0,5,7,0,8,6,0,4] [] Required := by
  refine priced 9998 [(175,p 0x64c5a862d264c41c5a0c5513c718838c2),(264,p 0x64c5a862d254941c4a0c3cd24418820c2),(789,p 0x64c5a862d24c941c420c3cd24418820c2),(351,p 0x3262d42d6926420e3cb1c318818c2)] ?_
  decide +kernel

theorem step44660 : Forces 13 101 9 [2,1,0,0,0,5,7,0,0,6,8,4] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step19836 : Forces 13 101 8 [2,1,0,0,0,5,7,0,0,6,0,4] [] Required := by
  refine splitGap ?_ step44654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44655⟩, step44656⟩, step44657⟩, True.intro⟩, True.intro⟩, step44658⟩, step44659⟩, True.intro⟩, step44660⟩, True.intro⟩
  decide +kernel

theorem step44661 : Forces 13 101 9 [2,1,0,0,0,5,0,7,0,6,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step44662 : Forces 13 101 9 [2,1,8,0,0,5,0,7,0,6,0,4] [] Required := by
  refine priced 10000 [(339,p 0x64c5a8c98941528e62678c41862083102),(1017,p 0x64c5a8a94941120e61a58841842082102),(508,p 0x64c5a8a9294111ce61a2108),(339,p 0x16b58739c294a),(848,p 0xb5ac294a)] ?_
  decide +kernel

theorem step92003 : Forces 13 101 10 [2,1,0,8,0,5,0,7,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step92004 : Forces 13 101 10 [2,1,9,8,0,5,0,7,0,6,0,4] [] Required := by
  refine priced 9998 [(45,p 0x3262d464c4a0b96731320a40e51862883142),(128,p 0x3262d464c4a0b96731120a40c51862883142),(45,p 0x3262d464c4a0a9473111ca40c51862883142),(21,p 0xc98b51931282241cc4472903146),(12,p 0x64c5a8c98941120e6223148),(145,p 0x64c5a8c98941120e61e3148),(160,p 0x64c5a8c94941120e61e3148),(780,p 0x64c5a8b94941120e61e3148),(20,p 0x64c5a8b92941120e61e3148),(140,p 0x19316a16949120e61e3148),(66,p 0x64c5a84a52448398314a),(140,p 0x64c5a84a523c7398314a)] ?_
  decide +kernel

theorem step92005 : Forces 13 101 10 [2,1,0,8,9,5,0,7,0,6,0,4] [] Required := by
  refine priced 13 [(1,p 0x3262d464c4a0a94730939441c834618830c2)] ?_
  decide +kernel

theorem step92006 : Forces 13 101 10 [2,1,0,8,0,5,9,7,0,6,0,4] [] Required := by
  refine priced 10003 [(417,p 0x3262d464c4a05a4e292622414834618830c2),(694,p 0x19316a2e525025271e314824418820c2),(139,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step92007 : Forces 13 101 10 [2,1,0,8,0,5,0,7,9,6,0,4] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step155352 : Forces 13 101 11 [2,1,0,8,0,5,0,7,0,6,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step155353 : Forces 13 101 11 [2,1,10,8,0,5,0,7,0,6,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step155354 : Forces 13 101 11 [2,1,0,8,10,5,0,7,0,6,9,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step155355 : Forces 13 101 11 [2,1,0,8,0,5,10,7,0,6,9,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step155356 : Forces 13 101 11 [2,1,0,8,0,5,0,7,10,6,9,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step92008 : Forces 13 101 10 [2,1,0,8,0,5,0,7,0,6,9,4] [] Required := by
  refine splitGap ?_ step155352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155353⟩, True.intro⟩, step155354⟩, True.intro⟩, step155355⟩, True.intro⟩, step155356⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44663 : Forces 13 101 9 [2,1,0,8,0,5,0,7,0,6,0,4] [] Required := by
  refine splitGap ?_ step92003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92004⟩, True.intro⟩, step92005⟩, True.intro⟩, step92006⟩, True.intro⟩, step92007⟩, True.intro⟩, step92008⟩, True.intro⟩
  decide +kernel

theorem step92009 : Forces 13 101 10 [2,1,0,0,8,5,0,7,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step92010 : Forces 13 101 10 [2,1,9,0,8,5,0,7,0,6,0,4] [] Required := by
  refine priced 10002 [(172,p 0x3262d464c4a0a94730939478c41862083102),(345,p 0x3262d464c4a0a92730839478c41862083102),(173,p 0x3262d464c4a0a92730839468c41862082902),(689,p 0x19316a2a4a504473982908),(862,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step92011 : Forces 13 101 10 [2,1,0,9,8,5,0,7,0,6,0,4] [] Required := by
  refine priced 13 [(1,p 0x3262d464c4a0a94730939441c834618830c2)] ?_
  decide +kernel

theorem step92012 : Forces 13 101 10 [2,1,0,0,8,5,9,7,0,6,0,4] [] Required := by
  refine priced 10000 [(476,p 0x3262d464c4a05a4e292612929134618830c2),(476,p 0x64c5a8a92940d1c318818c2),(953,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step92013 : Forces 13 101 10 [2,1,0,0,8,5,0,7,9,6,0,4] [] Required := by
  refine priced 42 [(3,p 0x3262d4316918b41728e612728f34618830c2),(1,p 0x64c5a888e730b1c318818c2),(1,p 0xc96b5091c318818c2)] ?_
  decide +kernel

theorem step92014 : Forces 13 101 10 [2,1,0,0,8,5,0,7,0,6,9,4] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step44664 : Forces 13 101 9 [2,1,0,0,8,5,0,7,0,6,0,4] [] Required := by
  refine splitGap ?_ step92009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92010⟩, step92011⟩, True.intro⟩, True.intro⟩, step92012⟩, True.intro⟩, step92013⟩, True.intro⟩, step92014⟩, True.intro⟩
  decide +kernel

theorem step92015 : Forces 13 101 10 [2,1,0,0,0,5,8,7,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step92016 : Forces 13 101 10 [2,1,9,0,0,5,8,7,0,6,0,4] [] Required := by
  refine priced 10001 [(89,p 0x3262d464c4a0624e2d262a89041882083902),(415,p 0x19316a2a525025271e58841842082102),(1069,p 0xc98b51529281e58841842082102),(415,p 0xc98b51529281e2108),(475,p 0x325ad425291a2108)] ?_
  decide +kernel

theorem step92017 : Forces 13 101 10 [2,1,0,9,0,5,8,7,0,6,0,4] [] Required := by
  refine priced 10002 [(833,p 0x19316a2e5250252722394824418820c2),(834,p 0x19316a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step92018 : Forces 13 101 10 [2,1,0,0,9,5,8,7,0,6,0,4] [] Required := by
  refine priced 10000 [(476,p 0x3262d464c4a05a4e292612929134618830c2),(476,p 0x64c5a8a92940d1c318818c2),(953,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step92019 : Forces 13 101 10 [2,1,0,0,0,5,8,7,9,6,0,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step92020 : Forces 13 101 10 [2,1,0,0,0,5,8,7,0,6,9,4] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step44665 : Forces 13 101 9 [2,1,0,0,0,5,8,7,0,6,0,4] [] Required := by
  refine splitGap ?_ step92015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92016⟩, step92017⟩, step92018⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92019⟩, True.intro⟩, step92020⟩, True.intro⟩
  decide +kernel

theorem step44666 : Forces 13 101 9 [2,1,0,0,0,5,0,7,8,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step92021 : Forces 13 101 10 [2,1,0,0,0,5,0,7,0,6,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step92022 : Forces 13 101 10 [2,1,9,0,0,5,0,7,0,6,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step155357 : Forces 13 101 11 [2,1,0,9,0,5,0,7,0,6,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step155358 : Forces 13 101 11 [2,1,10,9,0,5,0,7,0,6,8,4] [] Required := by
  refine priced 10003 [(556,p 0xc96941320e61e3148),(1111,p 0xb94941120e61a3148),(2222,p 0x739c294a)] ?_
  decide +kernel

theorem step155359 : Forces 13 101 11 [2,1,0,9,10,5,0,7,0,6,8,4] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step237112 : Forces 13 101 12 [2,1,0,9,0,5,10,7,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step237113 : Forces 13 101 12 [2,1,11,9,0,5,10,7,0,6,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step395755 : Forces 13 101 14 [2,1,0,9,11,5,10,7,0,6,8,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step395756 : Forces 13 101 14 [2,1,13,9,11,5,10,7,0,6,8,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step395757 : Forces 13 101 14 [2,1,0,9,11,5,10,7,13,6,8,4] [] Required := by
  refine collision 4 7 7 10 26 ?_
  decide +kernel

theorem step332602 : Forces 13 101 13 [2,1,0,9,11,5,10,7,0,6,8,4] [] Required := by
  refine splitGap ?_ step395755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395757⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237114 : Forces 13 101 12 [2,1,0,9,11,5,10,7,0,6,8,4] [] Required := by
  refine advance 10 12 ?_ step332602
  decide +kernel

theorem step237115 : Forces 13 101 12 [2,1,0,9,0,5,10,7,11,6,8,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step155360 : Forces 13 101 11 [2,1,0,9,0,5,10,7,0,6,8,4] [] Required := by
  refine splitGap ?_ step237112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237113⟩, True.intro⟩, step237114⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237115⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155361 : Forces 13 101 11 [2,1,0,9,0,5,0,7,10,6,8,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step92023 : Forces 13 101 10 [2,1,0,9,0,5,0,7,0,6,8,4] [] Required := by
  refine splitGap ?_ step155357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155358⟩, True.intro⟩, step155359⟩, True.intro⟩, step155360⟩, True.intro⟩, step155361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92024 : Forces 13 101 10 [2,1,0,0,9,5,0,7,0,6,8,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step92025 : Forces 13 101 10 [2,1,0,0,0,5,9,7,0,6,8,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step92026 : Forces 13 101 10 [2,1,0,0,0,5,0,7,9,6,8,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step44667 : Forces 13 101 9 [2,1,0,0,0,5,0,7,0,6,8,4] [] Required := by
  refine splitGap ?_ step92021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92022⟩, step92023⟩, step92024⟩, True.intro⟩, step92025⟩, True.intro⟩, step92026⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19837 : Forces 13 101 8 [2,1,0,0,0,5,0,7,0,6,0,4] [] Required := by
  refine splitGap ?_ step44661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44662⟩, step44663⟩, step44664⟩, True.intro⟩, step44665⟩, True.intro⟩, step44666⟩, True.intro⟩, step44667⟩, True.intro⟩
  decide +kernel

theorem step19838 : Forces 13 101 8 [2,1,0,0,0,5,0,0,7,6,0,4] [] Required := by
  refine priced 10002 [(294,p 0xc98b50c5a4caa51cc44f34618830c2),(662,p 0xc98b50c5a4aa641cc3cd24418820c2),(294,p 0xc98b50c5a4aa241cc3cd24318818c2),(221,p 0xc98b50c5a4aa239cc3cd24318818c2),(147,p 0x64c5a889e39cc3491c318818c2)] ?_
  decide +kernel

theorem step44668 : Forces 13 101 9 [2,1,0,0,0,5,0,0,0,6,7,4] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step44669 : Forces 13 101 9 [2,1,8,0,0,5,0,0,0,6,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step92027 : Forces 13 101 10 [2,1,0,8,0,5,0,0,0,6,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step92028 : Forces 13 101 10 [2,1,9,8,0,5,0,0,0,6,7,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step92029 : Forces 13 101 10 [2,1,0,8,9,5,0,0,0,6,7,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step155362 : Forces 13 101 11 [2,1,0,8,0,5,9,0,0,6,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step155363 : Forces 13 101 11 [2,1,10,8,0,5,9,0,0,6,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step332603 : Forces 13 101 13 [2,1,0,8,10,5,9,0,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step332604 : Forces 13 101 13 [2,1,12,8,10,5,9,0,0,6,7,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step448909 : Forces 13 101 17 [2,1,0,8,10,5,9,12,0,6,7,4] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448910 : Forces 13 101 17 [2,1,16,8,10,5,9,12,0,6,7,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step450989 : Forces 13 101 20 [2,1,0,8,10,5,9,12,16,6,7,4] [19] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step450990 : Forces 13 101 20 [2,1,19,8,10,5,9,12,16,6,7,4] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step450861 : Forces 13 101 19 [2,1,0,8,10,5,9,12,16,6,7,4] [] Required := by
  refine splitGap ?_ step450989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450990⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step450442 : Forces 13 101 18 [2,1,0,8,10,5,9,12,16,6,7,4] [] Required := by
  refine advance 3 5 ?_ step450861
  decide +kernel

theorem step448911 : Forces 13 101 17 [2,1,0,8,10,5,9,12,16,6,7,4] [] Required := by
  refine advance 9 12 ?_ step450442
  decide +kernel

theorem step443213 : Forces 13 101 16 [2,1,0,8,10,5,9,12,0,6,7,4] [] Required := by
  refine splitGap ?_ step448909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448911⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428990 : Forces 13 101 15 [2,1,0,8,10,5,9,12,0,6,7,4] [] Required := by
  refine advance 4 6 ?_ step443213
  decide +kernel

theorem step395758 : Forces 13 101 14 [2,1,0,8,10,5,9,12,0,6,7,4] [] Required := by
  refine advance 5 7 ?_ step428990
  decide +kernel

theorem step332605 : Forces 13 101 13 [2,1,0,8,10,5,9,12,0,6,7,4] [] Required := by
  refine advance 9 11 ?_ step395758
  decide +kernel

theorem step332606 : Forces 13 101 13 [2,1,0,8,10,5,9,0,12,6,7,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step237116 : Forces 13 101 12 [2,1,0,8,10,5,9,0,0,6,7,4] [] Required := by
  refine splitGap ?_ step332603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332604⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332605⟩, step332606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155364 : Forces 13 101 11 [2,1,0,8,10,5,9,0,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step237116
  decide +kernel

theorem step332607 : Forces 13 101 13 [2,1,0,8,0,5,9,10,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step332608 : Forces 13 101 13 [2,1,12,8,0,5,9,10,0,6,7,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step332609 : Forces 13 101 13 [2,1,0,8,12,5,9,10,0,6,7,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step332610 : Forces 13 101 13 [2,1,0,8,0,5,9,10,12,6,7,4] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step237117 : Forces 13 101 12 [2,1,0,8,0,5,9,10,0,6,7,4] [] Required := by
  refine splitGap ?_ step332607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332608⟩, True.intro⟩, step332609⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155365 : Forces 13 101 11 [2,1,0,8,0,5,9,10,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step237117
  decide +kernel

theorem step155366 : Forces 13 101 11 [2,1,0,8,0,5,9,0,10,6,7,4] [] Required := by
  refine priced 11 [(1,p 0x2a4a0e21061e394824418820c2),(1,p 0x264a0e21061e314824418818c2)] ?_
  decide +kernel

theorem step92030 : Forces 13 101 10 [2,1,0,8,0,5,9,0,0,6,7,4] [] Required := by
  refine splitGap ?_ step155362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155363⟩, True.intro⟩, step155364⟩, True.intro⟩, True.intro⟩, step155365⟩, step155366⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155367 : Forces 13 101 11 [2,1,0,8,0,5,0,9,0,6,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step155368 : Forces 13 101 11 [2,1,10,8,0,5,0,9,0,6,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step332611 : Forces 13 101 13 [2,1,0,8,10,5,0,9,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step332612 : Forces 13 101 13 [2,1,12,8,10,5,0,9,0,6,7,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step332613 : Forces 13 101 13 [2,1,0,8,10,5,12,9,0,6,7,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step332614 : Forces 13 101 13 [2,1,0,8,10,5,0,9,12,6,7,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step237118 : Forces 13 101 12 [2,1,0,8,10,5,0,9,0,6,7,4] [] Required := by
  refine splitGap ?_ step332611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332612⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332613⟩, True.intro⟩, step332614⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155369 : Forces 13 101 11 [2,1,0,8,10,5,0,9,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step237118
  decide +kernel

theorem step332615 : Forces 13 101 13 [2,1,0,8,0,5,10,9,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step332616 : Forces 13 101 13 [2,1,12,8,0,5,10,9,0,6,7,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step332617 : Forces 13 101 13 [2,1,0,8,12,5,10,9,0,6,7,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step332618 : Forces 13 101 13 [2,1,0,8,0,5,10,9,12,6,7,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step237119 : Forces 13 101 12 [2,1,0,8,0,5,10,9,0,6,7,4] [] Required := by
  refine splitGap ?_ step332615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332616⟩, True.intro⟩, step332617⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332618⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155370 : Forces 13 101 11 [2,1,0,8,0,5,10,9,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step237119
  decide +kernel

theorem step155371 : Forces 13 101 11 [2,1,0,8,0,5,0,9,10,6,7,4] [] Required := by
  refine priced 10002 [(556,p 0x1320e61e314824418820c2),(1111,p 0x1120e61a314824418820c2),(2222,p 0x739c294a)] ?_
  decide +kernel

theorem step92031 : Forces 13 101 10 [2,1,0,8,0,5,0,9,0,6,7,4] [] Required := by
  refine splitGap ?_ step155367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155368⟩, True.intro⟩, step155369⟩, True.intro⟩, step155370⟩, True.intro⟩, step155371⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92032 : Forces 13 101 10 [2,1,0,8,0,5,0,0,9,6,7,4] [] Required := by
  refine priced 10002 [(1667,p 0x55320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step44670 : Forces 13 101 9 [2,1,0,8,0,5,0,0,0,6,7,4] [] Required := by
  refine splitGap ?_ step92027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92028⟩, True.intro⟩, step92029⟩, True.intro⟩, step92030⟩, step92031⟩, step92032⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44671 : Forces 13 101 9 [2,1,0,0,8,5,0,0,0,6,7,4] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step44672 : Forces 13 101 9 [2,1,0,0,0,5,8,0,0,6,7,4] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step92033 : Forces 13 101 10 [2,1,0,0,0,5,0,8,0,6,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step92034 : Forces 13 101 10 [2,1,9,0,0,5,0,8,0,6,7,4] [] Required := by
  refine priced 5 [(1,p 0x54a4a0890730d2c420c2104),(1,p 0x4a521ce71a2108)] ?_
  decide +kernel

theorem step155372 : Forces 13 101 11 [2,1,0,9,0,5,0,8,0,6,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step155373 : Forces 13 101 11 [2,1,10,9,0,5,0,8,0,6,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step332619 : Forces 13 101 13 [2,1,0,9,10,5,0,8,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step332620 : Forces 13 101 13 [2,1,12,9,10,5,0,8,0,6,7,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step332621 : Forces 13 101 13 [2,1,0,9,10,5,12,8,0,6,7,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step332622 : Forces 13 101 13 [2,1,0,9,10,5,0,8,12,6,7,4] [] Required := by
  refine priced 6 [(1,p 0x4c839839ca24418820c2)] ?_
  decide +kernel

theorem step237120 : Forces 13 101 12 [2,1,0,9,10,5,0,8,0,6,7,4] [] Required := by
  refine splitGap ?_ step332619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332620⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332621⟩, True.intro⟩, step332622⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155374 : Forces 13 101 11 [2,1,0,9,10,5,0,8,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step237120
  decide +kernel

theorem step332623 : Forces 13 101 13 [2,1,0,9,0,5,10,8,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step332624 : Forces 13 101 13 [2,1,12,9,0,5,10,8,0,6,7,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step332625 : Forces 13 101 13 [2,1,0,9,12,5,10,8,0,6,7,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step332626 : Forces 13 101 13 [2,1,0,9,0,5,10,8,12,6,7,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step237121 : Forces 13 101 12 [2,1,0,9,0,5,10,8,0,6,7,4] [] Required := by
  refine splitGap ?_ step332623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332624⟩, True.intro⟩, step332625⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332626⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155375 : Forces 13 101 11 [2,1,0,9,0,5,10,8,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step237121
  decide +kernel

theorem step155376 : Forces 13 101 11 [2,1,0,9,0,5,0,8,10,6,7,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step92035 : Forces 13 101 10 [2,1,0,9,0,5,0,8,0,6,7,4] [] Required := by
  refine splitGap ?_ step155372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155373⟩, True.intro⟩, step155374⟩, True.intro⟩, step155375⟩, True.intro⟩, step155376⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155377 : Forces 13 101 11 [2,1,0,0,9,5,0,8,0,6,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step155378 : Forces 13 101 11 [2,1,10,0,9,5,0,8,0,6,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step332627 : Forces 13 101 13 [2,1,0,10,9,5,0,8,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step332628 : Forces 13 101 13 [2,1,12,10,9,5,0,8,0,6,7,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step332629 : Forces 13 101 13 [2,1,0,10,9,5,12,8,0,6,7,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step443214 : Forces 13 101 16 [2,1,0,10,9,5,0,8,12,6,7,4] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step443215 : Forces 13 101 16 [2,1,15,10,9,5,0,8,12,6,7,4] [] Required := by
  refine collision 2 4 8 11 25 ?_
  decide +kernel

theorem step443216 : Forces 13 101 16 [2,1,0,10,9,5,15,8,12,6,7,4] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step428991 : Forces 13 101 15 [2,1,0,10,9,5,0,8,12,6,7,4] [] Required := by
  refine splitGap ?_ step443214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443215⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395759 : Forces 13 101 14 [2,1,0,10,9,5,0,8,12,6,7,4] [] Required := by
  refine advance 4 6 ?_ step428991
  decide +kernel

theorem step332630 : Forces 13 101 13 [2,1,0,10,9,5,0,8,12,6,7,4] [] Required := by
  refine advance 9 11 ?_ step395759
  decide +kernel

theorem step237122 : Forces 13 101 12 [2,1,0,10,9,5,0,8,0,6,7,4] [] Required := by
  refine splitGap ?_ step332627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332628⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332629⟩, True.intro⟩, step332630⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155379 : Forces 13 101 11 [2,1,0,10,9,5,0,8,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step237122
  decide +kernel

theorem step155380 : Forces 13 101 11 [2,1,0,0,9,5,10,8,0,6,7,4] [] Required := by
  refine priced 9 [(1,p 0xb92940d1c318818c2),(1,p 0x14948d1c318818c2),(1,p 0x14948b1c318818c2),(1,p 0x94a42108)] ?_
  decide +kernel

theorem step155381 : Forces 13 101 11 [2,1,0,0,9,5,0,8,10,6,7,4] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step92036 : Forces 13 101 10 [2,1,0,0,9,5,0,8,0,6,7,4] [] Required := by
  refine splitGap ?_ step155377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155378⟩, step155379⟩, True.intro⟩, True.intro⟩, step155380⟩, True.intro⟩, step155381⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92037 : Forces 13 101 10 [2,1,0,0,0,5,9,8,0,6,7,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step92038 : Forces 13 101 10 [2,1,0,0,0,5,0,8,9,6,7,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step44673 : Forces 13 101 9 [2,1,0,0,0,5,0,8,0,6,7,4] [] Required := by
  refine splitGap ?_ step92033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92034⟩, step92035⟩, step92036⟩, True.intro⟩, step92037⟩, True.intro⟩, step92038⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44674 : Forces 13 101 9 [2,1,0,0,0,5,0,0,8,6,7,4] [] Required := by
  refine priced 5 [(1,p 0xaa241cc3cd24418818c2)] ?_
  decide +kernel

theorem step19839 : Forces 13 101 8 [2,1,0,0,0,5,0,0,0,6,7,4] [] Required := by
  refine splitGap ?_ step44668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44669⟩, step44670⟩, step44671⟩, True.intro⟩, step44672⟩, step44673⟩, step44674⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19840 : Forces 13 101 8 [2,1,0,0,0,5,0,0,0,0,6,4] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f2c518828c2),(1,p 0xcb29a641cc3cd24418820c2),(1,p 0xca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step19841 : Forces 13 101 8 [2,1,7,0,0,5,0,0,0,0,6,4] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

end Pure13L101
