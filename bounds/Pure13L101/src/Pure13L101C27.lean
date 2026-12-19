import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10413 : Forces 13 101 8 [1,2,0,0,0,0,0,4,0,6,0,5] [7] Required := by
  refine priced 18 [(1,p 0x19316a3262504d344f2c518828c2),(1,p 0x19316a324a504d13cd24418820c2),(1,p 0x19316a264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step10414 : Forces 13 101 8 [1,2,7,0,0,0,0,4,0,6,0,5] [] Required := by
  refine priced 9999 [(526,p 0xc98b51931282a9a268a41852082902),(1053,p 0xc98b51529282289a58841842082102),(526,p 0xb5ac89a294a),(1053,p 0xb5ac318c)] ?_
  decide +kernel

theorem step22186 : Forces 13 101 9 [1,2,0,7,0,0,0,4,0,6,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step22187 : Forces 13 101 9 [1,2,8,7,0,0,0,4,0,6,0,5] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134d11ca40a51852882942),(1,p 0xc98b51925282689e3148),(1,p 0xc98b51325282279a2948)] ?_
  decide +kernel

theorem step22188 : Forces 13 101 9 [1,2,0,7,8,0,0,4,0,6,0,5] [] Required := by
  refine priced 9999 [(278,p 0x64c5a8c9894134c831441882c518828c2),(555,p 0x64c5a8c9894134c831439882c518828c2),(278,p 0x64c5a8b94941344831439882c518828c2)] ?_
  decide +kernel

theorem step22189 : Forces 13 101 9 [1,2,0,7,0,8,0,4,0,6,0,5] [] Required := by
  refine priced 10003 [(439,p 0x64c5a8c98941728e622414834618830c2),(87,p 0x64c5a8c96941320e61e314824418820c2),(351,p 0x64c5a8b94941320e61e314824418820c2),(88,p 0x64c5a8b94941120e61e314824418820c2),(175,p 0x64c5a8a94941120e61e314824418820c2),(88,p 0x64c5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step22190 : Forces 13 101 9 [1,2,0,7,0,0,8,4,0,6,0,5] [] Required := by
  refine priced 33 [(3,p 0x64c5a8c96940a49c9a239482c518828c2),(1,p 0x3262d45494a089a294824418820c2),(2,p 0xb5ac318c)] ?_
  decide +kernel

theorem step22191 : Forces 13 101 9 [1,2,0,7,0,0,0,4,8,6,0,5] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x3262d431692689e314824418820c2),(1,p 0x19316a2279a29481c318818c2)] ?_
  decide +kernel

theorem step50021 : Forces 13 101 10 [1,2,0,7,0,0,0,4,0,6,8,5] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step50022 : Forces 13 101 10 [1,2,9,7,0,0,0,4,0,6,8,5] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step50023 : Forces 13 101 10 [1,2,0,7,9,0,0,4,0,6,8,5] [] Required := by
  refine priced 10000 [(333,p 0xc9894174c8314418834618830c2),(334,p 0xc98941544831439882c518828c2),(333,p 0xc96941344831439882c518828c2),(333,p 0x1e318c)] ?_
  decide +kernel

theorem step100620 : Forces 13 101 11 [1,2,0,7,0,9,0,4,0,6,8,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step100621 : Forces 13 101 11 [1,2,10,7,0,9,0,4,0,6,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step100622 : Forces 13 101 11 [1,2,0,7,10,9,0,4,0,6,8,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step100623 : Forces 13 101 11 [1,2,0,7,0,9,10,4,0,6,8,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step100624 : Forces 13 101 11 [1,2,0,7,0,9,0,4,10,6,8,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step50024 : Forces 13 101 10 [1,2,0,7,0,9,0,4,0,6,8,5] [] Required := by
  refine splitGap ?_ step100620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100621⟩, True.intro⟩, step100622⟩, True.intro⟩, step100623⟩, True.intro⟩, step100624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50025 : Forces 13 101 10 [1,2,0,7,0,0,9,4,0,6,8,5] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step50026 : Forces 13 101 10 [1,2,0,7,0,0,0,4,9,6,8,5] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step22192 : Forces 13 101 9 [1,2,0,7,0,0,0,4,0,6,8,5] [] Required := by
  refine splitGap ?_ step50021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50022⟩, True.intro⟩, step50023⟩, step50024⟩, step50025⟩, True.intro⟩, step50026⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10415 : Forces 13 101 8 [1,2,0,7,0,0,0,4,0,6,0,5] [] Required := by
  refine splitGap ?_ step22186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22187⟩, True.intro⟩, step22188⟩, step22189⟩, step22190⟩, True.intro⟩, step22191⟩, True.intro⟩, step22192⟩, True.intro⟩
  decide +kernel

theorem step22193 : Forces 13 101 9 [1,2,0,0,7,0,0,4,0,6,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step22194 : Forces 13 101 9 [1,2,8,0,7,0,0,4,0,6,0,5] [] Required := by
  refine priced 10001 [(556,p 0x64c5a8c9894154c831468a41852082902),(555,p 0x64c5a8b94941544831468a41852082902),(278,p 0x2d6b22318c),(1389,p 0xb5ac318c)] ?_
  decide +kernel

theorem step22195 : Forces 13 101 9 [1,2,0,8,7,0,0,4,0,6,0,5] [] Required := by
  refine priced 9999 [(278,p 0x64c5a8c9894134c831441882c518828c2),(555,p 0x64c5a8c9894134c831439882c518828c2),(278,p 0x64c5a8b94941344831439882c518828c2)] ?_
  decide +kernel

theorem step50027 : Forces 13 101 10 [1,2,0,0,7,8,0,4,0,6,0,5] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step50028 : Forces 13 101 10 [1,2,9,0,7,8,0,4,0,6,0,5] [] Required := by
  refine priced 9999 [(161,p 0x3262d464c4a0a94730939478c41862083102),(484,p 0x3262d464c4a0a92730839478c41862083102),(968,p 0x64b5a8992940839c2108),(645,p 0x192d6a12948839c2108)] ?_
  decide +kernel

theorem step50029 : Forces 13 101 10 [1,2,0,9,7,8,0,4,0,6,0,5] [] Required := by
  refine priced 10003 [(217,p 0x3262d464c4a0b94730939441c83c618830c2),(435,p 0x3262d464c4a0a92730839441c834618830c2),(218,p 0x3262d464c4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step50030 : Forces 13 101 10 [1,2,0,0,7,8,9,4,0,6,0,5] [] Required := by
  refine priced 10006 [(233,p 0x3262d464c4a0624e31261492913c618830c2),(232,p 0x19316a2a5250252712930d24418820c2),(698,p 0xc98b515292812938d24418820c2),(465,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step50031 : Forces 13 101 10 [1,2,0,0,7,8,0,4,9,6,0,5] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step50032 : Forces 13 101 10 [1,2,0,0,7,8,0,4,0,6,9,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step22196 : Forces 13 101 9 [1,2,0,0,7,8,0,4,0,6,0,5] [] Required := by
  refine splitGap ?_ step50027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50028⟩, step50029⟩, True.intro⟩, True.intro⟩, step50030⟩, True.intro⟩, step50031⟩, True.intro⟩, step50032⟩, True.intro⟩
  decide +kernel

theorem step50033 : Forces 13 101 10 [1,2,0,0,7,0,8,4,0,6,0,5] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step50034 : Forces 13 101 10 [1,2,9,0,7,0,8,4,0,6,0,5] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step50035 : Forces 13 101 10 [1,2,0,9,7,0,8,4,0,6,0,5] [] Required := by
  refine priced 3334 [(263,p 0x3262d464c4a0524e4c831441882c518828c2),(88,p 0x3262d454a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step50036 : Forces 13 101 10 [1,2,0,0,7,9,8,4,0,6,0,5] [] Required := by
  refine priced 10006 [(233,p 0x3262d464c4a0624e31261492913c618830c2),(232,p 0x19316a2a5250252712930d24418820c2),(698,p 0xc98b515292812938d24418820c2),(465,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step50037 : Forces 13 101 10 [1,2,0,0,7,0,8,4,9,6,0,5] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step100625 : Forces 13 101 11 [1,2,0,0,7,0,8,4,0,6,9,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step100626 : Forces 13 101 11 [1,2,10,0,7,0,8,4,0,6,9,5] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step100627 : Forces 13 101 11 [1,2,0,10,7,0,8,4,0,6,9,5] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step100628 : Forces 13 101 11 [1,2,0,0,7,10,8,4,0,6,9,5] [] Required := by
  refine priced 10006 [(556,p 0x64c4a0624e292612929134618830c2),(555,p 0x992940b1c318818c2),(556,p 0x12948b1c318818c2)] ?_
  decide +kernel

theorem step100629 : Forces 13 101 11 [1,2,0,0,7,0,8,4,10,6,9,5] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step50038 : Forces 13 101 10 [1,2,0,0,7,0,8,4,0,6,9,5] [] Required := by
  refine splitGap ?_ step100625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100626⟩, step100627⟩, True.intro⟩, step100628⟩, True.intro⟩, True.intro⟩, step100629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22197 : Forces 13 101 9 [1,2,0,0,7,0,8,4,0,6,0,5] [] Required := by
  refine splitGap ?_ step50033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50034⟩, step50035⟩, True.intro⟩, step50036⟩, True.intro⟩, True.intro⟩, step50037⟩, True.intro⟩, step50038⟩, True.intro⟩
  decide +kernel

theorem step22198 : Forces 13 101 9 [1,2,0,0,7,0,0,4,8,6,0,5] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f2c518828c2),(1,p 0x3262d431692688e628d24418820c2),(1,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step50039 : Forces 13 101 10 [1,2,0,0,7,0,0,4,0,6,8,5] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step50040 : Forces 13 101 10 [1,2,9,0,7,0,0,4,0,6,8,5] [] Required := by
  refine priced 9999 [(769,p 0xc96941344831468a41852082902),(769,p 0x99294113463142908),(770,p 0x99294113463142108),(769,p 0x1294913463142108)] ?_
  decide +kernel

theorem step50041 : Forces 13 101 10 [1,2,0,9,7,0,0,4,0,6,8,5] [] Required := by
  refine priced 10000 [(333,p 0xc9894174c8314418834618830c2),(334,p 0xc98941544831439882c518828c2),(333,p 0xc96941344831439882c518828c2),(333,p 0x1e318c)] ?_
  decide +kernel

theorem step100630 : Forces 13 101 11 [1,2,0,0,7,9,0,4,0,6,8,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step100631 : Forces 13 101 11 [1,2,10,0,7,9,0,4,0,6,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step100632 : Forces 13 101 11 [1,2,0,10,7,9,0,4,0,6,8,5] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step100633 : Forces 13 101 11 [1,2,0,0,7,9,10,4,0,6,8,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step100634 : Forces 13 101 11 [1,2,0,0,7,9,0,4,10,6,8,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step50042 : Forces 13 101 10 [1,2,0,0,7,9,0,4,0,6,8,5] [] Required := by
  refine splitGap ?_ step100630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100631⟩, step100632⟩, True.intro⟩, True.intro⟩, step100633⟩, True.intro⟩, step100634⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50043 : Forces 13 101 10 [1,2,0,0,7,0,9,4,0,6,8,5] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step50044 : Forces 13 101 10 [1,2,0,0,7,0,0,4,9,6,8,5] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step22199 : Forces 13 101 9 [1,2,0,0,7,0,0,4,0,6,8,5] [] Required := by
  refine splitGap ?_ step50039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50040⟩, step50041⟩, True.intro⟩, step50042⟩, step50043⟩, True.intro⟩, step50044⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10416 : Forces 13 101 8 [1,2,0,0,7,0,0,4,0,6,0,5] [] Required := by
  refine splitGap ?_ step22193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22194⟩, step22195⟩, True.intro⟩, step22196⟩, step22197⟩, True.intro⟩, step22198⟩, True.intro⟩, step22199⟩, True.intro⟩
  decide +kernel

theorem step22200 : Forces 13 101 9 [1,2,0,0,0,7,0,4,0,6,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22201 : Forces 13 101 9 [1,2,8,0,0,7,0,4,0,6,0,5] [] Required := by
  refine priced 10002 [(556,p 0x64c5a8c98941524e62268c41862083102),(277,p 0x64c5a8a94941120e61e58841842082102),(278,p 0x64c5a8a94941120e61a48841842082102),(833,p 0x64c5a899294111ce61a2108)] ?_
  decide +kernel

theorem step22202 : Forces 13 101 9 [1,2,0,8,0,7,0,4,0,6,0,5] [] Required := by
  refine priced 10003 [(439,p 0x64c5a8c98941728e622414834618830c2),(87,p 0x64c5a8c96941320e61e314824418820c2),(351,p 0x64c5a8b94941320e61e314824418820c2),(88,p 0x64c5a8b94941120e61e314824418820c2),(175,p 0x64c5a8a94941120e61e314824418820c2),(88,p 0x64c5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step50045 : Forces 13 101 10 [1,2,0,0,8,7,0,4,0,6,0,5] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step50046 : Forces 13 101 10 [1,2,9,0,8,7,0,4,0,6,0,5] [] Required := by
  refine priced 10004 [(667,p 0x3262d464c4a0a92730839478c41862083102),(666,p 0x19316a2a4a504473982108),(667,p 0x192d6a12948839c2108)] ?_
  decide +kernel

theorem step50047 : Forces 13 101 10 [1,2,0,9,8,7,0,4,0,6,0,5] [] Required := by
  refine priced 10003 [(217,p 0x3262d464c4a0b94730939441c83c618830c2),(435,p 0x3262d464c4a0a92730839441c834618830c2),(218,p 0x3262d464c4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step50048 : Forces 13 101 10 [1,2,0,0,8,7,9,4,0,6,0,5] [] Required := by
  refine priced 10006 [(556,p 0x3262d464c4a05a4e292612929134618830c2),(1111,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step50049 : Forces 13 101 10 [1,2,0,0,8,7,0,4,9,6,0,5] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step50050 : Forces 13 101 10 [1,2,0,0,8,7,0,4,0,6,9,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step22203 : Forces 13 101 9 [1,2,0,0,8,7,0,4,0,6,0,5] [] Required := by
  refine splitGap ?_ step50045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50046⟩, step50047⟩, True.intro⟩, True.intro⟩, step50048⟩, True.intro⟩, step50049⟩, True.intro⟩, step50050⟩, True.intro⟩
  decide +kernel

theorem step22204 : Forces 13 101 9 [1,2,0,0,0,7,8,4,0,6,0,5] [] Required := by
  refine priced 6 [(1,p 0x3262d45ca4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step22205 : Forces 13 101 9 [1,2,0,0,0,7,0,4,8,6,0,5] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step50051 : Forces 13 101 10 [1,2,0,0,0,7,0,4,0,6,8,5] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step50052 : Forces 13 101 10 [1,2,9,0,0,7,0,4,0,6,8,5] [] Required := by
  refine priced 10002 [(1429,p 0xa94941120e61a58841842082102),(714,p 0xa9294111ce61a2108),(2143,p 0x4a521ce71a2108)] ?_
  decide +kernel

theorem step100635 : Forces 13 101 11 [1,2,0,9,0,7,0,4,0,6,8,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step100636 : Forces 13 101 11 [1,2,10,9,0,7,0,4,0,6,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step100637 : Forces 13 101 11 [1,2,0,9,10,7,0,4,0,6,8,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step100638 : Forces 13 101 11 [1,2,0,9,0,7,10,4,0,6,8,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step100639 : Forces 13 101 11 [1,2,0,9,0,7,0,4,10,6,8,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step50053 : Forces 13 101 10 [1,2,0,9,0,7,0,4,0,6,8,5] [] Required := by
  refine splitGap ?_ step100635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100636⟩, True.intro⟩, step100637⟩, True.intro⟩, step100638⟩, True.intro⟩, step100639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100640 : Forces 13 101 11 [1,2,0,0,9,7,0,4,0,6,8,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step100641 : Forces 13 101 11 [1,2,10,0,9,7,0,4,0,6,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step100642 : Forces 13 101 11 [1,2,0,10,9,7,0,4,0,6,8,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step100643 : Forces 13 101 11 [1,2,0,0,9,7,10,4,0,6,8,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step100644 : Forces 13 101 11 [1,2,0,0,9,7,0,4,10,6,8,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step50054 : Forces 13 101 10 [1,2,0,0,9,7,0,4,0,6,8,5] [] Required := by
  refine splitGap ?_ step100640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100641⟩, step100642⟩, True.intro⟩, True.intro⟩, step100643⟩, True.intro⟩, step100644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50055 : Forces 13 101 10 [1,2,0,0,0,7,9,4,0,6,8,5] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step50056 : Forces 13 101 10 [1,2,0,0,0,7,0,4,9,6,8,5] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step22206 : Forces 13 101 9 [1,2,0,0,0,7,0,4,0,6,8,5] [] Required := by
  refine splitGap ?_ step50051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50052⟩, step50053⟩, step50054⟩, True.intro⟩, step50055⟩, True.intro⟩, step50056⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10417 : Forces 13 101 8 [1,2,0,0,0,7,0,4,0,6,0,5] [] Required := by
  refine splitGap ?_ step22200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22201⟩, step22202⟩, step22203⟩, True.intro⟩, step22204⟩, True.intro⟩, step22205⟩, True.intro⟩, step22206⟩, True.intro⟩
  decide +kernel

theorem step22207 : Forces 13 101 9 [1,2,0,0,0,0,7,4,0,6,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step22208 : Forces 13 101 9 [1,2,8,0,0,0,7,4,0,6,0,5] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step22209 : Forces 13 101 9 [1,2,0,8,0,0,7,4,0,6,0,5] [] Required := by
  refine priced 33 [(3,p 0x64c5a8c96940a49c9a239482c518828c2),(1,p 0x3262d45494a089a294824418820c2),(2,p 0xb5ac318c)] ?_
  decide +kernel

theorem step50057 : Forces 13 101 10 [1,2,0,0,8,0,7,4,0,6,0,5] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step50058 : Forces 13 101 10 [1,2,9,0,8,0,7,4,0,6,0,5] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step50059 : Forces 13 101 10 [1,2,0,9,8,0,7,4,0,6,0,5] [] Required := by
  refine priced 3334 [(263,p 0x3262d464c4a0524e4c831441882c518828c2),(88,p 0x3262d454a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step50060 : Forces 13 101 10 [1,2,0,0,8,9,7,4,0,6,0,5] [] Required := by
  refine priced 10006 [(556,p 0x3262d464c4a05a4e292612929134618830c2),(1111,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step50061 : Forces 13 101 10 [1,2,0,0,8,0,7,4,9,6,0,5] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step100645 : Forces 13 101 11 [1,2,0,0,8,0,7,4,0,6,9,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step100646 : Forces 13 101 11 [1,2,10,0,8,0,7,4,0,6,9,5] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step100647 : Forces 13 101 11 [1,2,0,10,8,0,7,4,0,6,9,5] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step100648 : Forces 13 101 11 [1,2,0,0,8,10,7,4,0,6,9,5] [] Required := by
  refine priced 10006 [(556,p 0x64c4a0624e292612929134618830c2),(555,p 0x992940b1c318818c2),(556,p 0x12948b1c318818c2)] ?_
  decide +kernel

theorem step100649 : Forces 13 101 11 [1,2,0,0,8,0,7,4,10,6,9,5] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step50062 : Forces 13 101 10 [1,2,0,0,8,0,7,4,0,6,9,5] [] Required := by
  refine splitGap ?_ step100645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100646⟩, step100647⟩, True.intro⟩, step100648⟩, True.intro⟩, True.intro⟩, step100649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22210 : Forces 13 101 9 [1,2,0,0,8,0,7,4,0,6,0,5] [] Required := by
  refine splitGap ?_ step50057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50058⟩, step50059⟩, True.intro⟩, step50060⟩, True.intro⟩, True.intro⟩, step50061⟩, True.intro⟩, step50062⟩, True.intro⟩
  decide +kernel

theorem step22211 : Forces 13 101 9 [1,2,0,0,0,8,7,4,0,6,0,5] [] Required := by
  refine priced 6 [(1,p 0x3262d45ca4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step22212 : Forces 13 101 9 [1,2,0,0,0,0,7,4,8,6,0,5] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step50063 : Forces 13 101 10 [1,2,0,0,0,0,7,4,0,6,8,5] [9] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step50064 : Forces 13 101 10 [1,2,9,0,0,0,7,4,0,6,8,5] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step100650 : Forces 13 101 11 [1,2,0,9,0,0,7,4,0,6,8,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step100651 : Forces 13 101 11 [1,2,10,9,0,0,7,4,0,6,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step100652 : Forces 13 101 11 [1,2,0,9,10,0,7,4,0,6,8,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step253202 : Forces 13 101 13 [1,2,0,9,0,10,7,4,0,6,8,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step253203 : Forces 13 101 13 [1,2,12,9,0,10,7,4,0,6,8,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step253204 : Forces 13 101 13 [1,2,0,9,12,10,7,4,0,6,8,5] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step253205 : Forces 13 101 13 [1,2,0,9,0,10,7,4,12,6,8,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step165870 : Forces 13 101 12 [1,2,0,9,0,10,7,4,0,6,8,5] [] Required := by
  refine splitGap ?_ step253202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253203⟩, True.intro⟩, step253204⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253205⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100653 : Forces 13 101 11 [1,2,0,9,0,10,7,4,0,6,8,5] [] Required := by
  refine advance 6 8 ?_ step165870
  decide +kernel

theorem step100654 : Forces 13 101 11 [1,2,0,9,0,0,7,4,10,6,8,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step50065 : Forces 13 101 10 [1,2,0,9,0,0,7,4,0,6,8,5] [] Required := by
  refine splitGap ?_ step100650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100651⟩, True.intro⟩, step100652⟩, step100653⟩, True.intro⟩, True.intro⟩, step100654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100655 : Forces 13 101 11 [1,2,0,0,9,0,7,4,0,6,8,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step100656 : Forces 13 101 11 [1,2,10,0,9,0,7,4,0,6,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step100657 : Forces 13 101 11 [1,2,0,10,9,0,7,4,0,6,8,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step100658 : Forces 13 101 11 [1,2,0,0,9,10,7,4,0,6,8,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step100659 : Forces 13 101 11 [1,2,0,0,9,0,7,4,10,6,8,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step50066 : Forces 13 101 10 [1,2,0,0,9,0,7,4,0,6,8,5] [] Required := by
  refine splitGap ?_ step100655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100656⟩, step100657⟩, True.intro⟩, step100658⟩, True.intro⟩, True.intro⟩, step100659⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100660 : Forces 13 101 11 [1,2,0,0,0,9,7,4,0,6,8,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step100661 : Forces 13 101 11 [1,2,10,0,0,9,7,4,0,6,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step253206 : Forces 13 101 13 [1,2,0,10,0,9,7,4,0,6,8,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step253207 : Forces 13 101 13 [1,2,12,10,0,9,7,4,0,6,8,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step432189 : Forces 13 101 16 [1,2,0,10,12,9,7,4,0,6,8,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432190 : Forces 13 101 16 [1,2,15,10,12,9,7,4,0,6,8,5] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step432191 : Forces 13 101 16 [1,2,0,10,12,9,7,4,15,6,8,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step403966 : Forces 13 101 15 [1,2,0,10,12,9,7,4,0,6,8,5] [] Required := by
  refine splitGap ?_ step432189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432191⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349113 : Forces 13 101 14 [1,2,0,10,12,9,7,4,0,6,8,5] [] Required := by
  refine advance 9 11 ?_ step403966
  decide +kernel

theorem step253208 : Forces 13 101 13 [1,2,0,10,12,9,7,4,0,6,8,5] [] Required := by
  refine advance 10 12 ?_ step349113
  decide +kernel

theorem step253209 : Forces 13 101 13 [1,2,0,10,0,9,7,4,12,6,8,5] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step165871 : Forces 13 101 12 [1,2,0,10,0,9,7,4,0,6,8,5] [] Required := by
  refine splitGap ?_ step253206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253207⟩, True.intro⟩, step253208⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253209⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100662 : Forces 13 101 11 [1,2,0,10,0,9,7,4,0,6,8,5] [] Required := by
  refine advance 6 8 ?_ step165871
  decide +kernel

theorem step100663 : Forces 13 101 11 [1,2,0,0,10,9,7,4,0,6,8,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step100664 : Forces 13 101 11 [1,2,0,0,0,9,7,4,10,6,8,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step50067 : Forces 13 101 10 [1,2,0,0,0,9,7,4,0,6,8,5] [] Required := by
  refine splitGap ?_ step100660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100661⟩, step100662⟩, step100663⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100664⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50068 : Forces 13 101 10 [1,2,0,0,0,0,7,4,9,6,8,5] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step22213 : Forces 13 101 9 [1,2,0,0,0,0,7,4,0,6,8,5] [] Required := by
  refine splitGap ?_ step50063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50064⟩, step50065⟩, step50066⟩, step50067⟩, True.intro⟩, True.intro⟩, step50068⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10418 : Forces 13 101 8 [1,2,0,0,0,0,7,4,0,6,0,5] [] Required := by
  refine splitGap ?_ step22207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22208⟩, step22209⟩, step22210⟩, step22211⟩, True.intro⟩, True.intro⟩, step22212⟩, True.intro⟩, step22213⟩, True.intro⟩
  decide +kernel

theorem step10419 : Forces 13 101 8 [1,2,0,0,0,0,0,4,7,6,0,5] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d344f2c518828c2),(1,p 0x64c5a862d24d13cd24418820c2),(1,p 0x3262d444f34b1c318818c2)] ?_
  decide +kernel

theorem step22214 : Forces 13 101 9 [1,2,0,0,0,0,0,4,0,6,7,5] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step22215 : Forces 13 101 9 [1,2,8,0,0,0,0,4,0,6,7,5] [] Required := by
  refine priced 10001 [(1667,p 0x1729282289a58841842082102),(1666,p 0x2529226962108)] ?_
  decide +kernel

theorem step50069 : Forces 13 101 10 [1,2,0,8,0,0,0,4,0,6,7,5] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step50070 : Forces 13 101 10 [1,2,9,8,0,0,0,4,0,6,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step100665 : Forces 13 101 11 [1,2,0,8,9,0,0,4,0,6,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step100666 : Forces 13 101 11 [1,2,10,8,9,0,0,4,0,6,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step165872 : Forces 13 101 12 [1,2,0,8,9,10,0,4,0,6,7,5] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step165873 : Forces 13 101 12 [1,2,11,8,9,10,0,4,0,6,7,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step403967 : Forces 13 101 15 [1,2,0,8,9,10,11,4,0,6,7,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step403968 : Forces 13 101 15 [1,2,14,8,9,10,11,4,0,6,7,5] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step403969 : Forces 13 101 15 [1,2,0,8,9,10,11,4,14,6,7,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step349114 : Forces 13 101 14 [1,2,0,8,9,10,11,4,0,6,7,5] [] Required := by
  refine splitGap ?_ step403967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403968⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403969⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253210 : Forces 13 101 13 [1,2,0,8,9,10,11,4,0,6,7,5] [] Required := by
  refine advance 9 11 ?_ step349114
  decide +kernel

theorem step165874 : Forces 13 101 12 [1,2,0,8,9,10,11,4,0,6,7,5] [] Required := by
  refine advance 10 12 ?_ step253210
  decide +kernel

theorem step165875 : Forces 13 101 12 [1,2,0,8,9,10,0,4,11,6,7,5] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step100667 : Forces 13 101 11 [1,2,0,8,9,10,0,4,0,6,7,5] [] Required := by
  refine splitGap ?_ step165872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165873⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165874⟩, True.intro⟩, step165875⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165876 : Forces 13 101 12 [1,2,0,8,9,0,10,4,0,6,7,5] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step165877 : Forces 13 101 12 [1,2,11,8,9,0,10,4,0,6,7,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step432192 : Forces 13 101 16 [1,2,0,8,9,11,10,4,0,6,7,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432193 : Forces 13 101 16 [1,2,15,8,9,11,10,4,0,6,7,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step432194 : Forces 13 101 16 [1,2,0,8,9,11,10,4,15,6,7,5] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step403970 : Forces 13 101 15 [1,2,0,8,9,11,10,4,0,6,7,5] [] Required := by
  refine splitGap ?_ step432192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432194⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349115 : Forces 13 101 14 [1,2,0,8,9,11,10,4,0,6,7,5] [] Required := by
  refine advance 6 8 ?_ step403970
  decide +kernel

theorem step253211 : Forces 13 101 13 [1,2,0,8,9,11,10,4,0,6,7,5] [] Required := by
  refine advance 9 11 ?_ step349115
  decide +kernel

theorem step165878 : Forces 13 101 12 [1,2,0,8,9,11,10,4,0,6,7,5] [] Required := by
  refine advance 10 12 ?_ step253211
  decide +kernel

theorem step165879 : Forces 13 101 12 [1,2,0,8,9,0,10,4,11,6,7,5] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step100668 : Forces 13 101 11 [1,2,0,8,9,0,10,4,0,6,7,5] [] Required := by
  refine splitGap ?_ step165876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165877⟩, True.intro⟩, True.intro⟩, step165878⟩, True.intro⟩, True.intro⟩, step165879⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100669 : Forces 13 101 11 [1,2,0,8,9,0,0,4,10,6,7,5] [] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step50071 : Forces 13 101 10 [1,2,0,8,9,0,0,4,0,6,7,5] [] Required := by
  refine splitGap ?_ step100665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100666⟩, True.intro⟩, True.intro⟩, step100667⟩, step100668⟩, True.intro⟩, step100669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100670 : Forces 13 101 11 [1,2,0,8,0,9,0,4,0,6,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step100671 : Forces 13 101 11 [1,2,10,8,0,9,0,4,0,6,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step100672 : Forces 13 101 11 [1,2,0,8,10,9,0,4,0,6,7,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step165880 : Forces 13 101 12 [1,2,0,8,0,9,10,4,0,6,7,5] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step165881 : Forces 13 101 12 [1,2,11,8,0,9,10,4,0,6,7,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step165882 : Forces 13 101 12 [1,2,0,8,11,9,10,4,0,6,7,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step165883 : Forces 13 101 12 [1,2,0,8,0,9,10,4,11,6,7,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step100673 : Forces 13 101 11 [1,2,0,8,0,9,10,4,0,6,7,5] [] Required := by
  refine splitGap ?_ step165880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165881⟩, True.intro⟩, step165882⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165883⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100674 : Forces 13 101 11 [1,2,0,8,0,9,0,4,10,6,7,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step50072 : Forces 13 101 10 [1,2,0,8,0,9,0,4,0,6,7,5] [] Required := by
  refine splitGap ?_ step100670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100671⟩, True.intro⟩, step100672⟩, True.intro⟩, step100673⟩, True.intro⟩, step100674⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50073 : Forces 13 101 10 [1,2,0,8,0,0,9,4,0,6,7,5] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step50074 : Forces 13 101 10 [1,2,0,8,0,0,0,4,9,6,7,5] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step22216 : Forces 13 101 9 [1,2,0,8,0,0,0,4,0,6,7,5] [] Required := by
  refine splitGap ?_ step50069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50070⟩, True.intro⟩, step50071⟩, step50072⟩, step50073⟩, True.intro⟩, step50074⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50075 : Forces 13 101 10 [1,2,0,0,8,0,0,4,0,6,7,5] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step50076 : Forces 13 101 10 [1,2,9,0,8,0,0,4,0,6,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step100675 : Forces 13 101 11 [1,2,0,9,8,0,0,4,0,6,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step100676 : Forces 13 101 11 [1,2,10,9,8,0,0,4,0,6,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step100677 : Forces 13 101 11 [1,2,0,9,8,10,0,4,0,6,7,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step165884 : Forces 13 101 12 [1,2,0,9,8,0,10,4,0,6,7,5] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step165885 : Forces 13 101 12 [1,2,11,9,8,0,10,4,0,6,7,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step432195 : Forces 13 101 16 [1,2,0,9,8,11,10,4,0,6,7,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432196 : Forces 13 101 16 [1,2,15,9,8,11,10,4,0,6,7,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step432197 : Forces 13 101 16 [1,2,0,9,8,11,10,4,15,6,7,5] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step403971 : Forces 13 101 15 [1,2,0,9,8,11,10,4,0,6,7,5] [] Required := by
  refine splitGap ?_ step432195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432196⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432197⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349116 : Forces 13 101 14 [1,2,0,9,8,11,10,4,0,6,7,5] [] Required := by
  refine advance 6 8 ?_ step403971
  decide +kernel

theorem step253212 : Forces 13 101 13 [1,2,0,9,8,11,10,4,0,6,7,5] [] Required := by
  refine advance 9 11 ?_ step349116
  decide +kernel

theorem step165886 : Forces 13 101 12 [1,2,0,9,8,11,10,4,0,6,7,5] [] Required := by
  refine advance 10 12 ?_ step253212
  decide +kernel

theorem step165887 : Forces 13 101 12 [1,2,0,9,8,0,10,4,11,6,7,5] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step100678 : Forces 13 101 11 [1,2,0,9,8,0,10,4,0,6,7,5] [] Required := by
  refine splitGap ?_ step165884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165885⟩, True.intro⟩, True.intro⟩, step165886⟩, True.intro⟩, True.intro⟩, step165887⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100679 : Forces 13 101 11 [1,2,0,9,8,0,0,4,10,6,7,5] [] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step50077 : Forces 13 101 10 [1,2,0,9,8,0,0,4,0,6,7,5] [] Required := by
  refine splitGap ?_ step100675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100676⟩, True.intro⟩, True.intro⟩, step100677⟩, step100678⟩, True.intro⟩, step100679⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100680 : Forces 13 101 11 [1,2,0,0,8,9,0,4,0,6,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step100681 : Forces 13 101 11 [1,2,10,0,8,9,0,4,0,6,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step100682 : Forces 13 101 11 [1,2,0,10,8,9,0,4,0,6,7,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step165888 : Forces 13 101 12 [1,2,0,0,8,9,10,4,0,6,7,5] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step165889 : Forces 13 101 12 [1,2,11,0,8,9,10,4,0,6,7,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step165890 : Forces 13 101 12 [1,2,0,11,8,9,10,4,0,6,7,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step165891 : Forces 13 101 12 [1,2,0,0,8,9,10,4,11,6,7,5] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step100683 : Forces 13 101 11 [1,2,0,0,8,9,10,4,0,6,7,5] [] Required := by
  refine splitGap ?_ step165888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165889⟩, step165890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165891⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100684 : Forces 13 101 11 [1,2,0,0,8,9,0,4,10,6,7,5] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step50078 : Forces 13 101 10 [1,2,0,0,8,9,0,4,0,6,7,5] [] Required := by
  refine splitGap ?_ step100680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100681⟩, step100682⟩, True.intro⟩, True.intro⟩, step100683⟩, True.intro⟩, step100684⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50079 : Forces 13 101 10 [1,2,0,0,8,0,9,4,0,6,7,5] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step50080 : Forces 13 101 10 [1,2,0,0,8,0,0,4,9,6,7,5] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step22217 : Forces 13 101 9 [1,2,0,0,8,0,0,4,0,6,7,5] [] Required := by
  refine splitGap ?_ step50075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50076⟩, step50077⟩, True.intro⟩, step50078⟩, step50079⟩, True.intro⟩, step50080⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50081 : Forces 13 101 10 [1,2,0,0,0,8,0,4,0,6,7,5] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step50082 : Forces 13 101 10 [1,2,9,0,0,8,0,4,0,6,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step100685 : Forces 13 101 11 [1,2,0,9,0,8,0,4,0,6,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step100686 : Forces 13 101 11 [1,2,10,9,0,8,0,4,0,6,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step100687 : Forces 13 101 11 [1,2,0,9,10,8,0,4,0,6,7,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step100688 : Forces 13 101 11 [1,2,0,9,0,8,10,4,0,6,7,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step100689 : Forces 13 101 11 [1,2,0,9,0,8,0,4,10,6,7,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step50083 : Forces 13 101 10 [1,2,0,9,0,8,0,4,0,6,7,5] [] Required := by
  refine splitGap ?_ step100685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100686⟩, True.intro⟩, step100687⟩, True.intro⟩, step100688⟩, True.intro⟩, step100689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100690 : Forces 13 101 11 [1,2,0,0,9,8,0,4,0,6,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step100691 : Forces 13 101 11 [1,2,10,0,9,8,0,4,0,6,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step165892 : Forces 13 101 12 [1,2,0,10,9,8,0,4,0,6,7,5] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step165893 : Forces 13 101 12 [1,2,11,10,9,8,0,4,0,6,7,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step165894 : Forces 13 101 12 [1,2,0,10,9,8,11,4,0,6,7,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step165895 : Forces 13 101 12 [1,2,0,10,9,8,0,4,11,6,7,5] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step100692 : Forces 13 101 11 [1,2,0,10,9,8,0,4,0,6,7,5] [] Required := by
  refine splitGap ?_ step165892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165893⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165894⟩, True.intro⟩, step165895⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100693 : Forces 13 101 11 [1,2,0,0,9,8,10,4,0,6,7,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step100694 : Forces 13 101 11 [1,2,0,0,9,8,0,4,10,6,7,5] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step50084 : Forces 13 101 10 [1,2,0,0,9,8,0,4,0,6,7,5] [] Required := by
  refine splitGap ?_ step100690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100691⟩, step100692⟩, True.intro⟩, True.intro⟩, step100693⟩, True.intro⟩, step100694⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50085 : Forces 13 101 10 [1,2,0,0,0,8,9,4,0,6,7,5] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step50086 : Forces 13 101 10 [1,2,0,0,0,8,0,4,9,6,7,5] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step22218 : Forces 13 101 9 [1,2,0,0,0,8,0,4,0,6,7,5] [] Required := by
  refine splitGap ?_ step50081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50082⟩, step50083⟩, step50084⟩, True.intro⟩, step50085⟩, True.intro⟩, step50086⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22219 : Forces 13 101 9 [1,2,0,0,0,0,8,4,0,6,7,5] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step22220 : Forces 13 101 9 [1,2,0,0,0,0,0,4,8,6,7,5] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step10420 : Forces 13 101 8 [1,2,0,0,0,0,0,4,0,6,7,5] [] Required := by
  refine splitGap ?_ step22214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22215⟩, step22216⟩, step22217⟩, step22218⟩, step22219⟩, True.intro⟩, step22220⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4165 : Forces 13 101 7 [1,2,0,0,0,0,0,4,0,6,0,5] [] Required := by
  refine splitGap ?_ step10413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10414⟩, step10415⟩, step10416⟩, step10417⟩, step10418⟩, True.intro⟩, step10419⟩, True.intro⟩, step10420⟩, True.intro⟩
  decide +kernel

theorem step10421 : Forces 13 101 8 [1,2,0,0,0,0,0,4,0,0,6,5] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d344f2c518828c2),(1,p 0xcb24a504d13cd24418820c2),(1,p 0xca64a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step10422 : Forces 13 101 8 [1,2,7,0,0,0,0,4,0,0,6,5] [] Required := by
  refine priced 10003 [(439,p 0x65931282a9a268c41862083102),(87,p 0x6592d28269a268a41852082902),(88,p 0x6572928269a268a41852082902),(88,p 0x65729282689e68a41852082902),(877,p 0x5d32528227962108),(614,p 0x1725291e6962108),(877,p 0x1525291e6962108)] ?_
  decide +kernel

end Pure13L101
