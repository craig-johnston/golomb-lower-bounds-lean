import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12414 : Forces 17 181 11 [1,6,0,0,4,0,8,0,0,0,0,0,0,9,3,2] [10] Required := by
  refine priced 282 [(4,p 0x218616d964b41ca92628f34618830c2),(4,p 0x218616d95cb41ca90628f34618830c2),(12,p 0x2185d6d95ca41c990628f34518828c2),(8,p 0x216d965754941c88e628b24418820c2),(4,p 0x1b6595d544841c78c62891c318818c2),(2,p 0x1b65755321080c63091c318818c2)] ?_
  decide +kernel

theorem step12415 : Forces 17 181 11 [1,6,10,0,4,0,8,0,0,0,0,0,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0xdb2baa99084063182108)] ?_
  decide +kernel

theorem step12416 : Forces 17 181 11 [1,6,0,10,4,0,8,0,0,0,0,0,0,9,3,2] [] Required := by
  refine collision 3 5 13 16 14 ?_
  decide +kernel

theorem step12417 : Forces 17 181 11 [1,6,0,0,4,10,8,0,0,0,0,0,0,9,3,2] [] Required := by
  refine collision 4 6 13 16 14 ?_
  decide +kernel

theorem step12418 : Forces 17 181 11 [1,6,0,0,4,0,8,10,0,0,0,0,0,9,3,2] [] Required := by
  refine priced 9996 [(55,p 0x10c30c2d98940c49cb96629344718838c2),(70,p 0x10c30b6c96940b49ca9462913c618830c2),(236,p 0x10c30b6c96940b49c992628f2c518828c2),(554,p 0x10c2db2b96940a49c990628f2c518828c2),(97,p 0x6d95d525291a318a1c318818c2),(444,p 0x195ca52818c6),(361,p 0x5ca52818c6)] ?_
  decide +kernel

theorem step12419 : Forces 17 181 11 [1,6,0,0,4,0,8,0,10,0,0,0,0,9,3,2] [] Required := by
  refine priced 10000 [(79,p 0x10c30b662925cb41ca92628f3c618830c2),(159,p 0x10c30b662925cb41c992628f34518828c2),(397,p 0x10c2eb262925ca41c990628f2c518828c2),(238,p 0x10c2db2629254a41c890628f2c518828c2),(397,p 0xeb2cae52924c841c78e628b1c318818c2),(476,p 0x5ca52818c6)] ?_
  decide +kernel

theorem step29103 : Forces 17 181 12 [1,6,0,0,4,0,8,0,0,10,0,0,0,9,3,2] [11] Required := by
  refine priced 282 [(4,p 0x10c309ab51964b41ca92628f34618830c2),(4,p 0x10c309ab5195cb41ca90628f34618830c2),(12,p 0x10c2e9ab5195ca41c990628f34518828c2),(8,p 0x10b6c98b51754941c88e628b24418820c2),(4,p 0xdb2c96b51544841c78c62891c318818c2),(2,p 0x36c96b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step29104 : Forces 17 181 12 [1,6,11,0,4,0,8,0,0,10,0,0,0,9,3,2] [] Required := by
  refine priced 10002 [(323,p 0x8616cc5a8cae520e44831468a41852082902),(645,p 0x8616cc5a8caa520e44831468a41852082902),(645,p 0x6d95cb5a8aa2420e3c63142908),(645,p 0xdb2b96b51321081a318a)] ?_
  decide +kernel

theorem step29105 : Forces 17 181 12 [1,6,0,11,4,0,8,0,0,10,0,0,0,9,3,2] [] Required := by
  refine priced 10001 [(120,p 0x8618505a8db25a0e54a31441883c718838c2),(205,p 0x86184d5a8cae5a0e4c9314398834618830c2),(48,p 0x8617cd5a8cae5a0e4c9314398834618830c2),(84,p 0x86174d5a8cae5a0e4c9314398834518828c2),(312,p 0x8616cc5a8cae520e44831431882c518828c2),(72,p 0x85d6cc5a8bae520e44831431882c518828c2),(48,p 0x3ecb25ad455321071e398a1c318818c2),(97,p 0x3acb25ad455321071e398a1c318818c2),(72,p 0xdb2b96b51521081a318a1c318818c2),(24,p 0xdb2b96b51321081a318a1c318818c2),(48,p 0xdb25ad64c8420318c1c318818c2)] ?_
  decide +kernel

theorem step29106 : Forces 17 181 12 [1,6,0,0,4,11,8,0,0,10,0,0,0,9,3,2] [] Required := by
  refine priced 10000 [(129,p 0x8618505a8db25a0e29061482913c718838c2),(23,p 0x86184d5a8cae5a0e250612828f3c618830c2),(251,p 0x8617cd5a8cae5a0e250612828f34618830c2),(106,p 0x8617cd5a8cae5a0e250612828f34518828c2),(8,p 0x8616cc5a8cae520e250610828d2c518828c2),(288,p 0x8616cc5a8cae520e210610828d2c518828c2),(8,p 0x8616cc5a8bae520e210610828d2c518828c2),(23,p 0x216592d6a2a990838b1c318818c2),(76,p 0x1d6592d6a2a990838b1c318818c2),(23,p 0x1d6572d6a2a990838b1c318818c2),(68,p 0x1b6572d6a2a89083891c318818c2),(8,p 0x6d95cb5a8a9084091c318818c2),(53,p 0x1b6572d6a2642101c318818c2),(15,p 0x6d92d6b2642101c318818c2),(53,p 0x6b5a2d6b2642101c318818c2)] ?_
  decide +kernel

theorem step29107 : Forces 17 181 12 [1,6,0,0,4,0,8,11,0,10,0,0,0,9,3,2] [] Required := by
  refine priced 9999 [(187,p 0x8618505a8d98940c49cb96629144718838c2),(54,p 0x8618505a8d98940c49ca9462913c618830c2),(88,p 0x8616cc5a8c96940b49c990628f2c518828c2),(549,p 0x8616cc5a8b96940a49c890628d2c518828c2),(165,p 0x36cae5ad425291a318a1c318818c2),(66,p 0x64b5ac18c6),(11,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step29108 : Forces 17 181 12 [1,6,0,0,4,0,8,0,11,10,0,0,0,9,3,2] [] Required := by
  refine priced 10000 [(149,p 0x8618505a86ad264b41ca9462913c718838c2),(30,p 0x86184d5a862d25cb41c992628f34518828c2),(654,p 0x8616cc5a862d25ca41c990628f2c518828c2),(119,p 0x85b64b5a85ad24c841c78e628b24318818c2),(119,p 0x85b64b5a85ad24c841c78e628b1c318818c2),(328,p 0x64b5ac18c6),(416,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step72696 : Forces 17 181 14 [1,6,0,0,4,0,8,0,0,10,11,0,0,9,3,2] [13] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41ca92628f34618830c2),(4,p 0x861418b1ac5195cb41ca90628f34618830c2),(12,p 0x861398b1ac5195ca41c990628f34518828c2),(8,p 0x85b318b18c51754941c88e628b24418820c2),(4,p 0x36c98c59544841c78c62891c318818c2),(2,p 0xd98c61321080c63091c318818c2)] ?_
  decide +kernel

theorem step117027 : Forces 17 181 16 [1,6,13,0,4,0,8,0,0,10,11,0,0,9,3,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628cb25a0e54931478c41862083102),(4,p 0x430a0c58d628cae5a0e54831478c41862083102),(12,p 0x4309cc58d628cae520e4c831478c41852082902),(8,p 0x42d98c58c628baa4a0e44731458841842082102),(4,p 0x1b64c62caa2420e3c63142108),(2,p 0x6cc63099084063182108)] ?_
  decide +kernel

theorem step117028 : Forces 17 181 16 [1,6,13,15,4,0,8,0,0,10,11,0,0,9,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step117029 : Forces 17 181 16 [1,6,13,0,4,15,8,0,0,10,11,0,0,9,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step148211 : Forces 17 181 17 [1,6,13,0,4,0,8,15,0,10,11,0,0,9,3,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e54931478c41862083102),(4,p 0x2185062c6b1464b4a05a4e54831478c41862083102),(12,p 0x2184e62c6b1464b4a0524e4c831478c41852082902),(8,p 0x216cc62c63145ca4a04a4e44731458841842082102),(4,p 0x1b64c62c52523c63142108),(2,p 0x1b318c1294863182108)] ?_
  decide +kernel

theorem step148212 : Forces 17 181 17 [1,6,13,16,4,0,8,15,0,10,11,0,0,9,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step148213 : Forces 17 181 17 [1,6,13,0,4,16,8,15,0,10,11,0,0,9,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step169642 : Forces 17 181 18 [1,6,13,0,4,0,8,15,16,10,11,0,0,9,3,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624631054931478c41862083102),(4,p 0x430a0c58d628631254831478c41862083102),(12,p 0x4309cc58d62863124c831478c41852082902),(8,p 0x216cc62c631444731458841842082102),(4,p 0xdb263163c63142108),(2,p 0xd98c6063182108)] ?_
  decide +kernel

theorem step169643 : Forces 17 181 18 [1,6,13,17,4,0,8,15,16,10,11,0,0,9,3,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step169644 : Forces 17 181 18 [1,6,13,0,4,17,8,15,16,10,11,0,0,9,3,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step176489 : Forces 17 181 19 [1,6,13,0,4,0,8,15,16,10,11,17,0,9,3,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5454931478c41862083102),(4,p 0x10a0d6106ac6b5454831478c41862083102),(12,p 0x10a0d60e6ac6b544c831478c41852082902),(8,p 0x426b5844731458841842082102),(4,p 0x6b5a3c63142108),(2,p 0x1ad6863182108)] ?_
  decide +kernel

theorem step176490 : Forces 17 181 19 [1,6,13,18,4,0,8,15,16,10,11,17,0,9,3,2] [] Required := by
  refine collision 0 4 9 12 38 ?_
  decide +kernel

theorem step176491 : Forces 17 181 19 [1,6,13,0,4,18,8,15,16,10,11,17,0,9,3,2] [] Required := by
  refine collision 5 7 8 10 26 ?_
  decide +kernel

theorem step176492 : Forces 17 181 19 [1,6,13,0,4,0,8,15,16,10,11,17,18,9,3,2] [] Required := by
  refine collision 6 10 11 16 49 ?_
  decide +kernel

theorem step169645 : Forces 17 181 18 [1,6,13,0,4,0,8,15,16,10,11,17,0,9,3,2] [] Required := by
  refine splitGap ?_ step176489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176490⟩, True.intro⟩, step176491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176492⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169646 : Forces 17 181 18 [1,6,13,0,4,0,8,15,16,10,11,0,17,9,3,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step148214 : Forces 17 181 17 [1,6,13,0,4,0,8,15,16,10,11,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step169642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169643⟩, True.intro⟩, step169644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169645⟩, step169646⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148215 : Forces 17 181 17 [1,6,13,0,4,0,8,15,0,10,11,16,0,9,3,2] [] Required := by
  refine priced 10003 [(385,p 0x10a0d6106ac83546cc4a0624e54a31488e41872083902),(384,p 0x8506b06b5664b4a0524e44831468a41852082902)] ?_
  decide +kernel

theorem step148216 : Forces 17 181 17 [1,6,13,0,4,0,8,15,0,10,11,0,16,9,3,2] [] Required := by
  refine priced 10000 [(294,p 0x84f62c6b1464b4a0524e44831478a41852082902),(588,p 0x84d62c63145cb4a0524e44831468a41852082902),(883,p 0x19318b2a4a503c73142908)] ?_
  decide +kernel

theorem step117030 : Forces 17 181 16 [1,6,13,0,4,0,8,15,0,10,11,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step148211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148212⟩, True.intro⟩, step148213⟩, True.intro⟩, True.intro⟩, step148214⟩, True.intro⟩, True.intro⟩, step148215⟩, step148216⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148217 : Forces 17 181 17 [1,6,13,0,4,0,8,0,15,10,11,0,0,9,3,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e54931478c41862083102),(4,p 0x2185062c6b1431892e5a0e54831478c41862083102),(12,p 0x2184e62c6b1431892e520e4c831478c41852082902),(8,p 0x10b66316318a2a4a0e44731458841842082102),(4,p 0x6d9318b22420e3c63142108),(2,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step148218 : Forces 17 181 17 [1,6,13,16,4,0,8,0,15,10,11,0,0,9,3,2] [] Required := by
  refine collision 0 4 8 11 36 ?_
  decide +kernel

theorem step148219 : Forces 17 181 17 [1,6,13,0,4,16,8,0,15,10,11,0,0,9,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step169647 : Forces 17 181 18 [1,6,13,0,4,0,8,16,15,10,11,0,0,9,3,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624631054931478c41862083102),(4,p 0x430a0c58d628631254831478c41862083102),(12,p 0x4309cc58d62863124c831478c41852082902),(8,p 0x216cc62c631444731458841842082102),(4,p 0xdb263163c63142108),(2,p 0xd98c6063182108)] ?_
  decide +kernel

theorem step169648 : Forces 17 181 18 [1,6,13,17,4,0,8,16,15,10,11,0,0,9,3,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step169649 : Forces 17 181 18 [1,6,13,0,4,17,8,16,15,10,11,0,0,9,3,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step176493 : Forces 17 181 19 [1,6,13,0,4,0,8,16,15,10,11,17,0,9,3,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5454931478c41862083102),(4,p 0x10a0d6106ac6b5454831478c41862083102),(12,p 0x10a0d60e6ac6b544c831478c41852082902),(8,p 0x426b5844731458841842082102),(4,p 0x6b5a3c63142108),(2,p 0x1ad6863182108)] ?_
  decide +kernel

theorem step176494 : Forces 17 181 19 [1,6,13,18,4,0,8,16,15,10,11,17,0,9,3,2] [] Required := by
  refine collision 0 4 9 12 38 ?_
  decide +kernel

theorem step176495 : Forces 17 181 19 [1,6,13,0,4,18,8,16,15,10,11,17,0,9,3,2] [] Required := by
  refine priced 2 [(1,p 0xe6b42908)] ?_
  decide +kernel

theorem step176496 : Forces 17 181 19 [1,6,13,0,4,0,8,16,15,10,11,17,18,9,3,2] [] Required := by
  refine collision 6 10 11 16 49 ?_
  decide +kernel

theorem step169650 : Forces 17 181 18 [1,6,13,0,4,0,8,16,15,10,11,17,0,9,3,2] [] Required := by
  refine splitGap ?_ step176493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176494⟩, True.intro⟩, step176495⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176496⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169651 : Forces 17 181 18 [1,6,13,0,4,0,8,16,15,10,11,0,17,9,3,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step148220 : Forces 17 181 17 [1,6,13,0,4,0,8,16,15,10,11,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step169647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169648⟩, True.intro⟩, step169649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169650⟩, step169651⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148221 : Forces 17 181 17 [1,6,13,0,4,0,8,0,15,10,11,16,0,9,3,2] [] Required := by
  refine priced 10003 [(385,p 0x10a0d6106ac835435a932620e54a31488e41872083902),(384,p 0x42835835ab2e520e44831468a41852082902)] ?_
  decide +kernel

theorem step148222 : Forces 17 181 17 [1,6,13,0,4,0,8,0,15,10,11,0,16,9,3,2] [] Required := by
  refine collision 8 10 12 14 25 ?_
  decide +kernel

theorem step117031 : Forces 17 181 16 [1,6,13,0,4,0,8,0,15,10,11,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step148217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148218⟩, True.intro⟩, step148219⟩, True.intro⟩, step148220⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148221⟩, step148222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117032 : Forces 17 181 16 [1,6,13,0,4,0,8,0,0,10,11,15,0,9,3,2] [] Required := by
  refine priced 9995 [(256,p 0x2141ac20d5906a8db2620e54a31488e41872083902),(513,p 0x2141ac1cd58d6a8cae520e4c831478c41852082902),(513,p 0x264210)] ?_
  decide +kernel

theorem step117033 : Forces 17 181 16 [1,6,13,0,4,0,8,0,0,10,11,0,15,9,3,2] [] Required := by
  refine priced 10000 [(577,p 0x10a0c58d628cae5a0e4c831478c41852082902),(192,p 0x109ac58c628bae520e44831468a41852082902),(962,p 0xc630aa2420e3c63142908)] ?_
  decide +kernel

theorem step92531 : Forces 17 181 15 [1,6,13,0,4,0,8,0,0,10,11,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step117027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117028⟩, True.intro⟩, step117029⟩, True.intro⟩, step117030⟩, step117031⟩, True.intro⟩, True.intro⟩, step117032⟩, step117033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72697 : Forces 17 181 14 [1,6,13,0,4,0,8,0,0,10,11,0,0,9,3,2] [] Required := by
  refine advance 13 16 ?_ step92531
  decide +kernel

theorem step72698 : Forces 17 181 14 [1,6,0,13,4,0,8,0,0,10,11,0,0,9,3,2] [] Required := by
  refine priced 10001 [(120,p 0x430a0c590628db25a0e54a31441883c718838c2),(205,p 0x430a0c58d628cae5a0e4c9314398834618830c2),(48,p 0x4309ec58d628cae5a0e4c9314398834618830c2),(84,p 0x4309cc58d628cae5a0e4c9314398834518828c2),(312,p 0x4309ac58c628cae520e44831431882c518828c2),(72,p 0x42e9ac58c628bae520e44831431882c518828c2),(48,p 0xfb2631655321071e398a1c318818c2),(97,p 0xeb2631655321071e398a1c318818c2),(72,p 0xd98c61521081a318a1c318818c2),(24,p 0xd98c61321081a318a1c318818c2),(48,p 0x3663184c8420318c1c318818c2)] ?_
  decide +kernel

theorem step72699 : Forces 17 181 14 [1,6,0,0,4,13,8,0,0,10,11,0,0,9,3,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step72700 : Forces 17 181 14 [1,6,0,0,4,0,8,13,0,10,11,0,0,9,3,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step72701 : Forces 17 181 14 [1,6,0,0,4,0,8,0,13,10,11,0,0,9,3,2] [] Required := by
  refine priced 9999 [(182,p 0x430a0c5906286b1264b41ca9462913c718838c2),(363,p 0x4309cc58d62863125cb41c992628f34518828c2),(273,p 0x4309ac58c62863125ca41c890628f2c518828c2),(91,p 0x10b663164c841c78e628b1c318818c2),(909,p 0x18c6)] ?_
  decide +kernel

theorem step72702 : Forces 17 181 14 [1,6,0,0,4,0,8,0,0,10,11,13,0,9,3,2] [] Required := by
  refine priced 10007 [(323,p 0x42835841ab20d51b64c41ca9462913c718838c2),(215,p 0x4283583dab1ad5195cb41c990628f34518828c2),(215,p 0x2141ac1ad5995ca41c890628f2c518828c2),(215,p 0x4c842018c6)] ?_
  decide +kernel

theorem step72703 : Forces 17 181 14 [1,6,0,0,4,0,8,0,0,10,11,0,13,9,3,2] [] Required := by
  refine priced 10001 [(851,p 0x21398b1ac5195ca41c990628f34518828c2),(213,p 0xc98c5954c841c78e628b1c318818c2),(213,p 0x18c61544841c78c62891c318818c2)] ?_
  decide +kernel

theorem step54383 : Forces 17 181 13 [1,6,0,0,4,0,8,0,0,10,11,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step72696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72697⟩, step72698⟩, True.intro⟩, step72699⟩, True.intro⟩, step72700⟩, step72701⟩, True.intro⟩, True.intro⟩, step72702⟩, step72703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29109 : Forces 17 181 12 [1,6,0,0,4,0,8,0,0,10,11,0,0,9,3,2] [] Required := by
  refine advance 13 15 ?_ step54383
  decide +kernel

theorem step29110 : Forces 17 181 12 [1,6,0,0,4,0,8,0,0,10,0,11,0,9,3,2] [] Required := by
  refine priced 9997 [(286,p 0x8506b10a0b51b64c41ca9462913c718838c2),(110,p 0x8506b0e9ab5195ca41c992628f34518828c2),(54,p 0x8506b0e9ab5195ca41c990628f34518828c2),(109,p 0x8506b0d98b5195ca41c990628f2c518828c2),(246,p 0x8506b0d98b5195ca41c890628d2c518828c2),(27,p 0x84d6b0c96b5154c841c78e62891c318818c2)] ?_
  decide +kernel

theorem step29111 : Forces 17 181 12 [1,6,0,0,4,0,8,0,0,10,0,0,11,9,3,2] [] Required := by
  refine priced 10000 [(778,p 0x42e9ab5195ca41c990628f34518828c2),(195,p 0x36c98b51754941c88e628b24418820c2),(78,p 0x36c96b51754941c88e628b1c318818c2),(38,p 0x32c96b5154c841c78e628b1c318818c2),(117,p 0x32c96b51544841c78c62891c318818c2),(117,p 0x32b96b51544841c78c62891c318818c2)] ?_
  decide +kernel

theorem step12420 : Forces 17 181 11 [1,6,0,0,4,0,8,0,0,10,0,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step29103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29104⟩, step29105⟩, True.intro⟩, step29106⟩, True.intro⟩, step29107⟩, step29108⟩, True.intro⟩, step29109⟩, step29110⟩, step29111⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29112 : Forces 17 181 12 [1,6,0,0,4,0,8,0,0,0,10,0,0,9,3,2] [11] Required := by
  refine priced 282 [(4,p 0x10c283166d964b41ca92628f34618830c2),(4,p 0x10c283166d95cb41ca90628f34618830c2),(12,p 0x10c273166d95ca41c990628f34518828c2),(8,p 0x10b6631665754941c88e628b24418820c2),(4,p 0xdb263165d544841c78c62891c318818c2),(2,p 0x36631855321080c63091c318818c2)] ?_
  decide +kernel

theorem step29113 : Forces 17 181 12 [1,6,11,0,4,0,8,0,0,0,10,0,0,9,3,2] [] Required := by
  refine priced 10007 [(313,p 0x861418b36cae5a0e4c931478e41862083102),(312,p 0x85f358b32baa4a0e44831468a41852082902),(313,p 0x85d358b32baa4a0e44831468a41852082902),(1250,p 0xd98c6154c8420318c),(625,p 0xc630aa64210),(624,p 0x2a4a52),(313,p 0x5294)] ?_
  decide +kernel

theorem step29114 : Forces 17 181 12 [1,6,0,11,4,0,8,0,0,0,10,0,0,9,3,2] [] Required := by
  refine priced 10001 [(120,p 0x861418b42db25a0e54a31441883c718838c2),(205,p 0x861418b36cae5a0e4c9314398834618830c2),(48,p 0x8613d8b36cae5a0e4c9314398834618830c2),(84,p 0x861398b36cae5a0e4c9314398834518828c2),(312,p 0x861358b32cae520e44831431882c518828c2),(72,p 0x85d358b32bae520e44831431882c518828c2),(48,p 0x3ec98c59755321071e398a1c318818c2),(97,p 0x3ac98c59755321071e398a1c318818c2),(72,p 0x3663185d521081a318a1c318818c2),(24,p 0x3663185d321081a318a1c318818c2),(48,p 0xd98c6154c8420318c1c318818c2)] ?_
  decide +kernel

theorem step29115 : Forces 17 181 12 [1,6,0,0,4,11,8,0,0,0,10,0,0,9,3,2] [] Required := by
  refine priced 10000 [(129,p 0x861418b42db25a0e29061482913c718838c2),(23,p 0x861418b36cae5a0e250612828f3c618830c2),(251,p 0x8613d8b36cae5a0e250612828f34618830c2),(106,p 0x8613d8b36cae5a0e250612828f34518828c2),(8,p 0x861358b32cae520e250610828d2c518828c2),(288,p 0x861358b32cae520e210610828d2c518828c2),(8,p 0x861358b32bae520e210610828d2c518828c2),(23,p 0x2164c62cbaa990838b1c318818c2),(76,p 0x1d64c62cbaa990838b1c318818c2),(23,p 0x74c630baa990838b1c318818c2),(68,p 0x6cc630baa89083891c318818c2),(8,p 0x1b318c2ea9084091c318818c2),(53,p 0x6cc630ba642101c318818c2),(15,p 0x6cc630aa642101c318818c2),(53,p 0xd6b4aa642101c318818c2)] ?_
  decide +kernel

theorem step29116 : Forces 17 181 12 [1,6,0,0,4,0,8,11,0,0,10,0,0,9,3,2] [] Required := by
  refine priced 10000 [(188,p 0x861418b36c96940b49ca9262913c618830c2),(375,p 0x861418b36c96940b49c992628f34518828c2),(188,p 0x861398b32c96940b49c990628f34518828c2),(94,p 0x85f358b32b96940a49c990628f2c518828c2),(47,p 0xdb263165ca4a478c62891c318818c2),(47,p 0x318c2a4a521c318818c2),(798,p 0xa52818c6)] ?_
  decide +kernel

theorem step29117 : Forces 17 181 12 [1,6,0,0,4,0,8,0,11,0,10,0,0,9,3,2] [] Required := by
  refine priced 9998 [(231,p 0x861418b3662925cb41c992628f3c618830c2),(325,p 0x861418b3662925cb41c992628f34518828c2),(138,p 0x861398b3262925cb41c992628f34518828c2),(139,p 0x85f358b3262925ca41c890628f2c518828c2),(139,p 0x759318b2e5a924c841c78e628b1c318818c2),(695,p 0xa52818c6)] ?_
  decide +kernel

theorem step72704 : Forces 17 181 14 [1,6,0,0,4,0,8,0,0,11,10,0,0,9,3,2] [13] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41ca92628f34618830c2),(4,p 0x861418b1ac5195cb41ca90628f34618830c2),(12,p 0x861398b1ac5195ca41c990628f34518828c2),(8,p 0x85b318b18c51754941c88e628b24418820c2),(4,p 0x36c98c59544841c78c62891c318818c2),(2,p 0xd98c61321080c63091c318818c2)] ?_
  decide +kernel

theorem step117034 : Forces 17 181 16 [1,6,13,0,4,0,8,0,0,11,10,0,0,9,3,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628cb25a0e54931478c41862083102),(4,p 0x430a0c58d628cae5a0e54831478c41862083102),(12,p 0x4309cc58d628cae520e4c831478c41852082902),(8,p 0x42d98c58c628baa4a0e44731458841842082102),(4,p 0x1b64c62caa2420e3c63142108),(2,p 0x6cc63099084063182108)] ?_
  decide +kernel

theorem step117035 : Forces 17 181 16 [1,6,13,15,4,0,8,0,0,11,10,0,0,9,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step117036 : Forces 17 181 16 [1,6,13,0,4,15,8,0,0,11,10,0,0,9,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step148223 : Forces 17 181 17 [1,6,13,0,4,0,8,15,0,11,10,0,0,9,3,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e54931478c41862083102),(4,p 0x2185062c6b1464b4a05a4e54831478c41862083102),(12,p 0x2184e62c6b1464b4a0524e4c831478c41852082902),(8,p 0x216cc62c63145ca4a04a4e44731458841842082102),(4,p 0x1b64c62c52523c63142108),(2,p 0x1b318c1294863182108)] ?_
  decide +kernel

theorem step148224 : Forces 17 181 17 [1,6,13,16,4,0,8,15,0,11,10,0,0,9,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step148225 : Forces 17 181 17 [1,6,13,0,4,16,8,15,0,11,10,0,0,9,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step169652 : Forces 17 181 18 [1,6,13,0,4,0,8,15,16,11,10,0,0,9,3,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624631054931478c41862083102),(4,p 0x430a0c58d628631254831478c41862083102),(12,p 0x4309cc58d62863124c831478c41852082902),(8,p 0x216cc62c631444731458841842082102),(4,p 0xdb263163c63142108),(2,p 0xd98c6063182108)] ?_
  decide +kernel

theorem step169653 : Forces 17 181 18 [1,6,13,17,4,0,8,15,16,11,10,0,0,9,3,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step169654 : Forces 17 181 18 [1,6,13,0,4,17,8,15,16,11,10,0,0,9,3,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step169655 : Forces 17 181 18 [1,6,13,0,4,0,8,15,16,11,10,17,0,9,3,2] [] Required := by
  refine collision 8 10 10 12 27 ?_
  decide +kernel

theorem step169656 : Forces 17 181 18 [1,6,13,0,4,0,8,15,16,11,10,0,17,9,3,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step148226 : Forces 17 181 17 [1,6,13,0,4,0,8,15,16,11,10,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step169652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169653⟩, True.intro⟩, step169654⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169655⟩, step169656⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148227 : Forces 17 181 17 [1,6,13,0,4,0,8,15,0,11,10,16,0,9,3,2] [] Required := by
  refine priced 10003 [(385,p 0x10a0d6106ac83546cc4a0624e54a31488e41872083902),(384,p 0x8506b06b5664b4a0524e44831468a41852082902)] ?_
  decide +kernel

theorem step148228 : Forces 17 181 17 [1,6,13,0,4,0,8,15,0,11,10,0,16,9,3,2] [] Required := by
  refine priced 10000 [(294,p 0x84f62c6b1464b4a0524e44831478a41852082902),(588,p 0x84d62c63145cb4a0524e44831468a41852082902),(883,p 0x19318b2a4a503c73142908)] ?_
  decide +kernel

theorem step117037 : Forces 17 181 16 [1,6,13,0,4,0,8,15,0,11,10,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step148223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148224⟩, True.intro⟩, step148225⟩, True.intro⟩, True.intro⟩, step148226⟩, True.intro⟩, True.intro⟩, step148227⟩, step148228⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148229 : Forces 17 181 17 [1,6,13,0,4,0,8,0,15,11,10,0,0,9,3,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e54931478c41862083102),(4,p 0x2185062c6b1431892e5a0e54831478c41862083102),(12,p 0x2184e62c6b1431892e520e4c831478c41852082902),(8,p 0x10b66316318a2a4a0e44731458841842082102),(4,p 0x6d9318b22420e3c63142108),(2,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step148230 : Forces 17 181 17 [1,6,13,16,4,0,8,0,15,11,10,0,0,9,3,2] [] Required := by
  refine collision 0 4 8 11 36 ?_
  decide +kernel

theorem step148231 : Forces 17 181 17 [1,6,13,0,4,16,8,0,15,11,10,0,0,9,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step169657 : Forces 17 181 18 [1,6,13,0,4,0,8,16,15,11,10,0,0,9,3,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624631054931478c41862083102),(4,p 0x430a0c58d628631254831478c41862083102),(12,p 0x4309cc58d62863124c831478c41852082902),(8,p 0x216cc62c631444731458841842082102),(4,p 0xdb263163c63142108),(2,p 0xd98c6063182108)] ?_
  decide +kernel

theorem step169658 : Forces 17 181 18 [1,6,13,17,4,0,8,16,15,11,10,0,0,9,3,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step169659 : Forces 17 181 18 [1,6,13,0,4,17,8,16,15,11,10,0,0,9,3,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step169660 : Forces 17 181 18 [1,6,13,0,4,0,8,16,15,11,10,17,0,9,3,2] [] Required := by
  refine priced 10003 [(492,p 0x10a0d6106ac6b544c931478c41852082902),(328,p 0x8506b06b5644831478a41852082902),(655,p 0x6b5a3c63142908)] ?_
  decide +kernel

theorem step169661 : Forces 17 181 18 [1,6,13,0,4,0,8,16,15,11,10,0,17,9,3,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step148232 : Forces 17 181 17 [1,6,13,0,4,0,8,16,15,11,10,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step169657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169658⟩, True.intro⟩, step169659⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169660⟩, step169661⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148233 : Forces 17 181 17 [1,6,13,0,4,0,8,0,15,11,10,16,0,9,3,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step148234 : Forces 17 181 17 [1,6,13,0,4,0,8,0,15,11,10,0,16,9,3,2] [] Required := by
  refine priced 10000 [(588,p 0x85062c6b1431892e5a0e4c831478a41852082902),(588,p 0x64c62c990838f1cc5162906),(589,p 0x64c62c990838f1cc5162106)] ?_
  decide +kernel

theorem step117038 : Forces 17 181 16 [1,6,13,0,4,0,8,0,15,11,10,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step148229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148230⟩, True.intro⟩, step148231⟩, True.intro⟩, step148232⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148233⟩, step148234⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117039 : Forces 17 181 16 [1,6,13,0,4,0,8,0,0,11,10,15,0,9,3,2] [] Required := by
  refine priced 9995 [(256,p 0x2141ac20d5906a8db2620e54a31488e41872083902),(513,p 0x2141ac1cd58d6a8cae520e4c831478c41852082902),(513,p 0x264210)] ?_
  decide +kernel

theorem step117040 : Forces 17 181 16 [1,6,13,0,4,0,8,0,0,11,10,0,15,9,3,2] [] Required := by
  refine priced 10000 [(577,p 0x10a0c58d628cae5a0e4c831478c41852082902),(192,p 0x109ac58c628bae520e44831468a41852082902),(962,p 0xc630aa2420e3c63142908)] ?_
  decide +kernel

theorem step92532 : Forces 17 181 15 [1,6,13,0,4,0,8,0,0,11,10,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step117034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117035⟩, True.intro⟩, step117036⟩, True.intro⟩, step117037⟩, step117038⟩, True.intro⟩, True.intro⟩, step117039⟩, step117040⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72705 : Forces 17 181 14 [1,6,13,0,4,0,8,0,0,11,10,0,0,9,3,2] [] Required := by
  refine advance 13 16 ?_ step92532
  decide +kernel

theorem step72706 : Forces 17 181 14 [1,6,0,13,4,0,8,0,0,11,10,0,0,9,3,2] [] Required := by
  refine priced 10001 [(120,p 0x430a0c590628db25a0e54a31441883c718838c2),(205,p 0x430a0c58d628cae5a0e4c9314398834618830c2),(48,p 0x4309ec58d628cae5a0e4c9314398834618830c2),(84,p 0x4309cc58d628cae5a0e4c9314398834518828c2),(312,p 0x4309ac58c628cae520e44831431882c518828c2),(72,p 0x42e9ac58c628bae520e44831431882c518828c2),(48,p 0xfb2631655321071e398a1c318818c2),(97,p 0xeb2631655321071e398a1c318818c2),(72,p 0xd98c61521081a318a1c318818c2),(24,p 0xd98c61321081a318a1c318818c2),(48,p 0x3663184c8420318c1c318818c2)] ?_
  decide +kernel

theorem step72707 : Forces 17 181 14 [1,6,0,0,4,13,8,0,0,11,10,0,0,9,3,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step72708 : Forces 17 181 14 [1,6,0,0,4,0,8,13,0,11,10,0,0,9,3,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step72709 : Forces 17 181 14 [1,6,0,0,4,0,8,0,13,11,10,0,0,9,3,2] [] Required := by
  refine priced 9999 [(182,p 0x430a0c5906286b1264b41ca9462913c718838c2),(363,p 0x4309cc58d62863125cb41c992628f34518828c2),(273,p 0x4309ac58c62863125ca41c890628f2c518828c2),(91,p 0x10b663164c841c78e628b1c318818c2),(909,p 0x18c6)] ?_
  decide +kernel

theorem step72710 : Forces 17 181 14 [1,6,0,0,4,0,8,0,0,11,10,13,0,9,3,2] [] Required := by
  refine priced 10007 [(323,p 0x42835841ab20d51b64c41ca9462913c718838c2),(215,p 0x4283583dab1ad5195cb41c990628f34518828c2),(215,p 0x2141ac1ad5995ca41c890628f2c518828c2),(215,p 0x4c842018c6)] ?_
  decide +kernel

theorem step72711 : Forces 17 181 14 [1,6,0,0,4,0,8,0,0,11,10,0,13,9,3,2] [] Required := by
  refine priced 10001 [(851,p 0x21398b1ac5195ca41c990628f34518828c2),(213,p 0xc98c5954c841c78e628b1c318818c2),(213,p 0x18c61544841c78c62891c318818c2)] ?_
  decide +kernel

theorem step54384 : Forces 17 181 13 [1,6,0,0,4,0,8,0,0,11,10,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step72704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72705⟩, step72706⟩, True.intro⟩, step72707⟩, True.intro⟩, step72708⟩, step72709⟩, True.intro⟩, True.intro⟩, step72710⟩, step72711⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29118 : Forces 17 181 12 [1,6,0,0,4,0,8,0,0,11,10,0,0,9,3,2] [] Required := by
  refine advance 13 15 ?_ step54384
  decide +kernel

theorem step29119 : Forces 17 181 12 [1,6,0,0,4,0,8,0,0,0,10,11,0,9,3,2] [] Required := by
  refine priced 9997 [(149,p 0x8506b0835685b64c41ca9462913c718838c2),(299,p 0x8506b083566d964b41c992628f3c618830c2),(298,p 0x8506b07b566d964b41c990628f34518828c2)] ?_
  decide +kernel

theorem step29120 : Forces 17 181 12 [1,6,0,0,4,0,8,0,0,0,10,0,11,9,3,2] [] Required := by
  refine priced 10000 [(714,p 0x4273166d95ca41c990628f34518828c2),(715,p 0x3663165d54c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step12421 : Forces 17 181 11 [1,6,0,0,4,0,8,0,0,0,10,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step29112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29113⟩, step29114⟩, True.intro⟩, step29115⟩, True.intro⟩, step29116⟩, step29117⟩, step29118⟩, True.intro⟩, step29119⟩, step29120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12422 : Forces 17 181 11 [1,6,0,0,4,0,8,0,0,0,0,10,0,9,3,2] [] Required := by
  refine priced 9999 [(151,p 0x10a0d62185b64c41ca9462913c718838c2),(139,p 0x10a0d6216d964b41c992628f3c618830c2),(93,p 0x10a0d6216d95ca41c992628f34518828c2),(24,p 0x10a0d61d6595ca41c990628f2c518828c2),(46,p 0x10a0d61b65954a41c990628f2c518828c2),(418,p 0x10a0d61b65954a41c890628d2c518828c2),(604,p 0xbaa990840631818c6)] ?_
  decide +kernel

theorem step12423 : Forces 17 181 11 [1,6,0,0,4,0,8,0,0,0,0,0,10,9,3,2] [] Required := by
  refine priced 10001 [(120,p 0x86185b64b41ca9462913c718838c2),(205,p 0x8616d95cb41c992628f34618830c2),(48,p 0x85f6d95cb41c992628f34618830c2),(84,p 0x85d6d95cb41c992628f34518828c2),(312,p 0x85b6595ca41c890628d2c518828c2),(72,p 0x75b6575ca41c890628d2c518828c2),(145,p 0x6595d54c841c78e628b1c318818c2),(72,p 0x6575d521081a318a1c318818c2),(24,p 0x6575d321081a318a1c318818c2),(48,p 0x195d54c8420318c1c318818c2)] ?_
  decide +kernel

theorem step4302 : Forces 17 181 10 [1,6,0,0,4,0,8,0,0,0,0,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step12414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12415⟩, step12416⟩, True.intro⟩, step12417⟩, True.intro⟩, step12418⟩, step12419⟩, step12420⟩, step12421⟩, step12422⟩, step12423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2164 : Forces 17 181 9 [1,6,0,0,4,0,0,8,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(49,p 0x86186185931282ea9462913c618830c2),(48,p 0x8618616d931282ea92629134618830c2),(291,p 0x8618616d931282ea92628f34618830c2),(49,p 0x8618616d931282e992628f34618830c2),(194,p 0x86185b6d72d282a990628d2c518828c2),(194,p 0x86185b6572d282a890628d2c518828c2),(49,p 0x8616d96572d2826890628d2c518828c2),(243,p 0x216d95d725292268c62891c318818c2),(48,p 0xf738b94a50739c18c6)] ?_
  decide +kernel

end Pure17L181
