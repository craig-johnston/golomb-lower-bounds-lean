import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step17851 : Forces 17 181 12 [1,3,0,0,6,0,8,0,9,0,0,0,0,10,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10c30b6629264b41ca92628f34618830c2),(4,p 0x10c30b662925cb41ca90628f34618830c2),(12,p 0x10c2eb662925ca41c990628f34518828c2),(8,p 0x10b6cb25a9254941c88e628b24418820c2),(4,p 0xdb2cae529244841c78c62891c318818c2),(2,p 0x36cae529421080c63091c318818c2)] ?_
  decide +kernel

theorem step17852 : Forces 17 181 12 [1,3,11,0,6,0,8,0,9,0,0,0,0,10,5,2] [] Required := by
  refine collision 0 3 13 15 15 ?_
  decide +kernel

theorem step17853 : Forces 17 181 12 [1,3,0,11,6,0,8,0,9,0,0,0,0,10,5,2] [] Required := by
  refine collision 3 5 13 16 17 ?_
  decide +kernel

theorem step17854 : Forces 17 181 12 [1,3,0,0,6,11,8,0,9,0,0,0,0,10,5,2] [] Required := by
  refine collision 4 6 13 16 17 ?_
  decide +kernel

theorem step17855 : Forces 17 181 12 [1,3,0,0,6,0,8,11,9,0,0,0,0,10,5,2] [] Required := by
  refine priced 10002 [(161,p 0x86185b314918a40b51ca92628f34618830c2),(69,p 0x86175b314916a40b51ca92628f34518828c2),(254,p 0x86175b314916a40b51c992628f34518828c2),(46,p 0x8616d9314916a40b51c992628f2c518828c2),(23,p 0x8616d9314916a40a51c992628f2c518828c2),(46,p 0x8616d9314916a40a51c992628d2c518828c2),(254,p 0x8616d9314916a40a51c990628d2c518828c2),(69,p 0x8616592d4914a40a51c990628d2c518828c2),(46,p 0x42db2b94a48a52078e628b1c318818c2),(253,p 0x1b657294a0c63091c318818c2)] ?_
  decide +kernel

theorem step35974 : Forces 17 181 13 [1,3,0,0,6,0,8,0,9,11,0,0,0,10,5,2] [12] Required := by
  refine priced 282 [(4,p 0x86184d5a862d264b41ca92628f34618830c2),(4,p 0x86184d5a862d25cb41ca90628f34618830c2),(12,p 0x86174d5a862d25ca41c990628f34518828c2),(8,p 0x85b64c5a85ad254941c88e628b24418820c2),(4,p 0x36cb25ad444841c78c62891c318818c2),(2,p 0xdb25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step35975 : Forces 17 181 13 [1,3,12,0,6,0,8,0,9,11,0,0,0,10,5,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step35976 : Forces 17 181 13 [1,3,0,12,6,0,8,0,9,11,0,0,0,10,5,2] [] Required := by
  refine priced 10000 [(24,p 0x430be6ad4316932620e54a31449883c718838c2),(47,p 0x430ba6ad431692e5a0e54a31449883c718838c2),(739,p 0x430ba6ad431692e520e4c8314398834518828c2),(47,p 0x430b662d431692e520e4c8314398834518828c2),(119,p 0x42db262d431692e520e44731431882c518828c2)] ?_
  decide +kernel

theorem step35977 : Forces 17 181 13 [1,3,0,0,6,12,8,0,9,11,0,0,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step35978 : Forces 17 181 13 [1,3,0,0,6,0,8,12,9,11,0,0,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step59038 : Forces 17 181 14 [1,3,0,0,6,0,8,0,9,11,12,0,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step59039 : Forces 17 181 14 [1,3,13,0,6,0,8,0,9,11,12,0,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step59040 : Forces 17 181 14 [1,3,0,13,6,0,8,0,9,11,12,0,0,10,5,2] [] Required := by
  refine priced 9996 [(75,p 0x2185062c7314358932620e54a31449883c718838c2),(57,p 0x2184e62c6b1431892e5a0e4c8314398834518828c2),(660,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(57,p 0x2174d62c631431892e520e44831439882c518828c2),(57,p 0x216cc62c631431892e520e44731439882c518828c2),(19,p 0x859318b2a4a0e44731439882c518828c2),(56,p 0x859318b2a4a0e44731431882c518828c2)] ?_
  decide +kernel

theorem step59041 : Forces 17 181 14 [1,3,0,0,6,13,8,0,9,11,12,0,0,10,5,2] [] Required := by
  refine priced 10003 [(741,p 0x2185062c6b1431892e5a0e290612828f34618830c2),(185,p 0x1d318c1084091c318818c2),(185,p 0x318c1084091c318818c2)] ?_
  decide +kernel

theorem step59042 : Forces 17 181 14 [1,3,0,0,6,0,8,13,9,11,12,0,0,10,5,2] [] Required := by
  refine priced 10002 [(175,p 0x10c28316358a18c48c620a92628f34618830c2),(527,p 0x861398b1ac50c624990628f34518828c2),(351,p 0x42d98c58c62888e628b24418820c2),(175,p 0x1b64c62c78c62891c318818c2)] ?_
  decide +kernel

theorem step76349 : Forces 17 181 15 [1,3,0,0,6,0,8,0,9,11,12,13,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step76350 : Forces 17 181 15 [1,3,14,0,6,0,8,0,9,11,12,13,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step76351 : Forces 17 181 15 [1,3,0,14,6,0,8,0,9,11,12,13,0,10,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step76352 : Forces 17 181 15 [1,3,0,0,6,14,8,0,9,11,12,13,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step76353 : Forces 17 181 15 [1,3,0,0,6,0,8,14,9,11,12,13,0,10,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step76354 : Forces 17 181 15 [1,3,0,0,6,0,8,0,9,11,12,13,14,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x64b41ca92628f34618830c2),(4,p 0x5cb41ca90628f34618830c2),(12,p 0x5ca41c990628f34518828c2),(8,p 0x54941c88e628b24418820c2),(4,p 0x44841c78c62891c318818c2),(2,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step59043 : Forces 17 181 14 [1,3,0,0,6,0,8,0,9,11,12,13,0,10,5,2] [] Required := by
  refine splitGap ?_ step76349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76350⟩, step76351⟩, True.intro⟩, step76352⟩, True.intro⟩, step76353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76354⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59044 : Forces 17 181 14 [1,3,0,0,6,0,8,0,9,11,12,0,13,10,5,2] [] Required := by
  refine collision 9 11 12 14 23 ?_
  decide +kernel

theorem step35979 : Forces 17 181 13 [1,3,0,0,6,0,8,0,9,11,12,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step59038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59039⟩, step59040⟩, True.intro⟩, step59041⟩, True.intro⟩, step59042⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59043⟩, step59044⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59045 : Forces 17 181 14 [1,3,0,0,6,0,8,0,9,11,0,12,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41ca92628f34618830c2),(4,p 0x42835884d5a862d25cb41ca90628f34618830c2),(12,p 0x42835874d5a862d25ca41c990628f34518828c2),(8,p 0x426b5864c5a85ad254941c88e628b24418820c2),(4,p 0x35ad325ad444841c78c62891c318818c2),(2,p 0xd6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step59046 : Forces 17 181 14 [1,3,13,0,6,0,8,0,9,11,0,12,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step59047 : Forces 17 181 14 [1,3,0,13,6,0,8,0,9,11,0,12,0,10,5,2] [] Required := by
  refine priced 10003 [(78,p 0x2141ac3a6ad4316932620e54931441883c618830c2),(781,p 0x2141ac3a6ad431692e520e4c8314398834518828c2),(79,p 0x2135ac3262d431692e520e44731431882c518828c2),(156,p 0xd6b4c96b51121071e318a1c318818c2)] ?_
  decide +kernel

theorem step59048 : Forces 17 181 14 [1,3,0,0,6,13,8,0,9,11,0,12,0,10,5,2] [] Required := by
  refine priced 10004 [(194,p 0x2141ac4282d4396932620e2d061482913c718838c2),(194,p 0x2141ac4282d43169325a0e29061482913c718838c2),(259,p 0x2141ac3662d431692a520e250610828f2c518828c2),(86,p 0x10a0d619316a16b495250710830b24418820c2),(388,p 0x6b5a2d6b1084091c318818c2),(172,p 0x842018c6)] ?_
  decide +kernel

theorem step59049 : Forces 17 181 14 [1,3,0,0,6,0,8,13,9,11,0,12,0,10,5,2] [] Required := by
  refine priced 10003 [(56,p 0x2141ac4272d4356918b40b59ca92628f2c518828c2),(321,p 0x2141ac3662d4316916b40b59ca92628f2c518828c2),(357,p 0x2141ac3662d4316916b40b59c990628d2c518828c2),(321,p 0x10a0d61b316a18b48b5a0990628d2c518828c2),(131,p 0x6b5a64b5a878c62891c318818c2),(38,p 0x1ad68b5ac318c1c318818c2)] ?_
  decide +kernel

theorem step59050 : Forces 17 181 14 [1,3,0,0,6,0,8,0,9,11,13,12,0,10,5,2] [] Required := by
  refine priced 10000 [(317,p 0x2141ac20d5906a8735264c41ca9462913c718838c2),(318,p 0x8506b06b565ca41c990628f2c518828c2),(159,p 0x8506b06b565ca41c890628d2c518828c2)] ?_
  decide +kernel

theorem step59051 : Forces 17 181 14 [1,3,0,0,6,0,8,0,9,11,0,12,13,10,5,2] [] Required := by
  refine priced 10003 [(5,p 0x8505a882d264c41cb9662933c718838c2),(166,p 0x84d5a862d264b41ca92628f34618830c2),(7,p 0x74d5a862d25cb41c992628f34518828c2),(578,p 0x74d5a862d25ca41c990628f34518828c2),(7,p 0x6cc5a862d25ca41c990628f34518828c2),(31,p 0x6cc5a85ad25ca41c890628d2c518828c2),(40,p 0x6cc5a85ad254941c890628b2c518828c2),(31,p 0x64c5a85ad254941c890628b2c518828c2),(72,p 0x64b5a85ad24c941c78e628b1c318818c2),(45,p 0x325ad44c841c78c628b1c318818c2),(115,p 0x325ad444841c78c62891c318818c2),(44,p 0x2e5ad444841c68c62891c318818c2),(37,p 0xb96b51121071a318a1c318818c2),(16,p 0x2e5ad421081a318a1c318818c2),(36,p 0xb96b508420318c1c318818c2)] ?_
  decide +kernel

theorem step35980 : Forces 17 181 13 [1,3,0,0,6,0,8,0,9,11,0,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step59045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59046⟩, step59047⟩, True.intro⟩, step59048⟩, True.intro⟩, step59049⟩, True.intro⟩, True.intro⟩, step59050⟩, True.intro⟩, step59051⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35981 : Forces 17 181 13 [1,3,0,0,6,0,8,0,9,11,0,0,12,10,5,2] [] Required := by
  refine priced 10002 [(116,p 0x2174d5a862d25ca41c992628f34518828c2),(465,p 0x2174d5a862d25ca41c990628f2c518828c2),(117,p 0x216cc5a862d25ca41c990628f2c518828c2),(116,p 0x216cc5a85ad254a41c88e628d2c518828c2),(465,p 0x1b64b5a85ad24c841c78e628b24318818c2),(233,p 0x195cb5a85ad24c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step17856 : Forces 17 181 12 [1,3,0,0,6,0,8,0,9,11,0,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step35974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35975⟩, step35976⟩, True.intro⟩, step35977⟩, True.intro⟩, step35978⟩, True.intro⟩, True.intro⟩, step35979⟩, step35980⟩, step35981⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35982 : Forces 17 181 13 [1,3,0,0,6,0,8,0,9,0,11,0,0,10,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41ca92628f34618830c2),(4,p 0x861418b3662925cb41ca90628f34618830c2),(12,p 0x861398b3662925ca41c990628f34518828c2),(8,p 0x85b318b325a9254941c88e628b24418820c2),(4,p 0x6d9318b2e529244841c78c62891c318818c2),(2,p 0x6cc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step35983 : Forces 17 181 13 [1,3,12,0,6,0,8,0,9,0,11,0,0,10,5,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step35984 : Forces 17 181 13 [1,3,0,12,6,0,8,0,9,0,11,0,0,10,5,2] [] Required := by
  refine priced 10002 [(71,p 0x4309cc59b31492e5a0e54931449883c718838c2),(737,p 0x4309cc59b31492e520e4c8314398834518828c2),(71,p 0x4309ac59931492e520e4c8314398834518828c2),(95,p 0x42d98c59931492e520e44731431882c518828c2)] ?_
  decide +kernel

theorem step35985 : Forces 17 181 13 [1,3,0,0,6,12,8,0,9,0,11,0,0,10,5,2] [] Required := by
  refine priced 9997 [(90,p 0x430a0c59d3549325a0e2d061482913c718838c2),(272,p 0x430a0c59d35492e5a0e2d061482913c718838c2),(90,p 0x430a0c59b31492e5a0e290612828f34618830c2),(181,p 0x430a0c59b31492e520e250612828f34518828c2),(121,p 0x10b663165cb524990838b1c318818c2),(151,p 0xdb263165ca52489083891c318818c2),(287,p 0x366318294a1084091c318818c2)] ?_
  decide +kernel

theorem step35986 : Forces 17 181 13 [1,3,0,0,6,0,8,12,9,0,11,0,0,10,5,2] [] Required := by
  refine priced 10002 [(134,p 0x4309cc599314916a40b51c992628f34518828c2),(671,p 0x4309cc599314916a40b51c992628d2c518828c2),(135,p 0x4309ac5992d4916a40a51c992628d2c518828c2),(134,p 0x216cc62cb96a48a520990628d2c518828c2),(67,p 0xdb263165ca52478c62891c318818c2)] ?_
  decide +kernel

theorem step59052 : Forces 17 181 14 [1,3,0,0,6,0,8,0,9,12,11,0,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step59053 : Forces 17 181 14 [1,3,13,0,6,0,8,0,9,12,11,0,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step59054 : Forces 17 181 14 [1,3,0,13,6,0,8,0,9,12,11,0,0,10,5,2] [] Required := by
  refine priced 9996 [(75,p 0x2185062c7314358932620e54a31449883c718838c2),(57,p 0x2184e62c6b1431892e5a0e4c8314398834518828c2),(660,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(57,p 0x2174d62c631431892e520e44831439882c518828c2),(57,p 0x216cc62c631431892e520e44731439882c518828c2),(19,p 0x859318b2a4a0e44731439882c518828c2),(56,p 0x859318b2a4a0e44731431882c518828c2)] ?_
  decide +kernel

theorem step59055 : Forces 17 181 14 [1,3,0,0,6,13,8,0,9,12,11,0,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step59056 : Forces 17 181 14 [1,3,0,0,6,0,8,13,9,12,11,0,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step76355 : Forces 17 181 15 [1,3,0,0,6,0,8,0,9,12,11,13,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step76356 : Forces 17 181 15 [1,3,14,0,6,0,8,0,9,12,11,13,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step76357 : Forces 17 181 15 [1,3,0,14,6,0,8,0,9,12,11,13,0,10,5,2] [] Required := by
  refine priced 9999 [(225,p 0x8506b0835639aa325a0e54931441883c618830c2),(168,p 0x8506b0835639aa2e5a0e4c9314418834618830c2),(337,p 0x42835839ab2e520e44831439882c518828c2),(225,p 0x2135ac2a4a0e44731431882c518828c2),(56,p 0x4210)] ?_
  decide +kernel

theorem step76358 : Forces 17 181 15 [1,3,0,0,6,14,8,0,9,12,11,13,0,10,5,2] [] Required := by
  refine priced 9999 [(119,p 0x10a0d6106ac835439a932620e2d061482913c718838c2),(357,p 0x8506b0835641aa2e5a0e29061282913c718838c2),(119,p 0x106b4990838b1c318818c2),(834,p 0xe6b4990838b1c318818c2)] ?_
  decide +kernel

theorem step76359 : Forces 17 181 15 [1,3,0,0,6,0,8,14,9,12,11,13,0,10,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step76360 : Forces 17 181 15 [1,3,0,0,6,0,8,0,9,12,11,13,14,10,5,2] [] Required := by
  refine collision 10 12 12 14 24 ?_
  decide +kernel

theorem step59057 : Forces 17 181 14 [1,3,0,0,6,0,8,0,9,12,11,13,0,10,5,2] [] Required := by
  refine splitGap ?_ step76355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76356⟩, step76357⟩, True.intro⟩, step76358⟩, True.intro⟩, step76359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76360⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59058 : Forces 17 181 14 [1,3,0,0,6,0,8,0,9,12,11,0,13,10,5,2] [] Required := by
  refine collision 9 11 12 14 23 ?_
  decide +kernel

theorem step35987 : Forces 17 181 13 [1,3,0,0,6,0,8,0,9,12,11,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step59052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59053⟩, step59054⟩, True.intro⟩, step59055⟩, True.intro⟩, step59056⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59057⟩, step59058⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59059 : Forces 17 181 14 [1,3,0,0,6,0,8,0,9,0,11,12,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41ca92628f34618830c2),(4,p 0x42835841ab3662925cb41ca90628f34618830c2),(12,p 0x42835839ab3662925ca41c990628f34518828c2),(8,p 0x2135ac325a9254941c88e628b24418820c2),(4,p 0x35ad2e529244841c78c62891c318818c2),(2,p 0xd6b4529421080c63091c318818c2)] ?_
  decide +kernel

theorem step59060 : Forces 17 181 14 [1,3,13,0,6,0,8,0,9,0,11,12,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step59061 : Forces 17 181 14 [1,3,0,13,6,0,8,0,9,0,11,12,0,10,5,2] [] Required := by
  refine priced 84 [(1,p 0x2141ac20d59b314932620e54931441883c718838c2),(6,p 0x2141ac1cd59b31492e520e4c8314398834518828c2),(1,p 0x109ad61931492e520e44731431882c518828c2)] ?_
  decide +kernel

theorem step59062 : Forces 17 181 14 [1,3,0,0,6,13,8,0,9,0,11,12,0,10,5,2] [] Required := by
  refine priced 10003 [(741,p 0x2141ac20d59b31492e5a0e290612828f34618830c2),(185,p 0x1cd69729491084091c318818c2),(185,p 0x1729491084091c318818c2)] ?_
  decide +kernel

theorem step59063 : Forces 17 181 14 [1,3,0,0,6,0,8,13,9,0,11,12,0,10,5,2] [] Required := by
  refine priced 5002 [(69,p 0x2141ac20d59b314918a40c51ca9262913c618830c2),(138,p 0x2141ac20d59b314918a40b51ca92628f34618830c2),(69,p 0x2141ac1cd59b314916a40b51c990628f34518828c2),(69,p 0x2141ac1cd599314916a40b51c990628d2c518828c2),(69,p 0x2141ac1cd599314916a40a51c990628d2c518828c2),(172,p 0x6b5a294a0c63091c318818c2)] ?_
  decide +kernel

theorem step76361 : Forces 17 181 15 [1,3,0,0,6,0,8,0,9,13,11,12,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step76362 : Forces 17 181 15 [1,3,14,0,6,0,8,0,9,13,11,12,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step76363 : Forces 17 181 15 [1,3,0,14,6,0,8,0,9,13,11,12,0,10,5,2] [] Required := by
  refine priced 9999 [(225,p 0x8506b0835639aa325a0e54931441883c618830c2),(168,p 0x8506b0835639aa2e5a0e4c9314418834618830c2),(337,p 0x42835839ab2e520e44831439882c518828c2),(225,p 0x2135ac2a4a0e44731431882c518828c2),(56,p 0x4210)] ?_
  decide +kernel

theorem step76364 : Forces 17 181 15 [1,3,0,0,6,14,8,0,9,13,11,12,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step76365 : Forces 17 181 15 [1,3,0,0,6,0,8,14,9,13,11,12,0,10,5,2] [] Required := by
  refine collision 7 9 10 12 23 ?_
  decide +kernel

theorem step76366 : Forces 17 181 15 [1,3,0,0,6,0,8,0,9,13,11,12,14,10,5,2] [] Required := by
  refine collision 9 11 12 14 24 ?_
  decide +kernel

theorem step59064 : Forces 17 181 14 [1,3,0,0,6,0,8,0,9,13,11,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step76361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76362⟩, step76363⟩, True.intro⟩, step76364⟩, True.intro⟩, step76365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76366⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59065 : Forces 17 181 14 [1,3,0,0,6,0,8,0,9,0,11,12,13,10,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step35988 : Forces 17 181 13 [1,3,0,0,6,0,8,0,9,0,11,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step59059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59060⟩, step59061⟩, True.intro⟩, step59062⟩, True.intro⟩, step59063⟩, True.intro⟩, step59064⟩, True.intro⟩, True.intro⟩, step59065⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35989 : Forces 17 181 13 [1,3,0,0,6,0,8,0,9,0,11,0,12,10,5,2] [] Required := by
  refine priced 10000 [(714,p 0x21398b3662925ca41c990628f34518828c2),(715,p 0x1b318b2e5a924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step17857 : Forces 17 181 12 [1,3,0,0,6,0,8,0,9,0,11,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step35982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35983⟩, step35984⟩, True.intro⟩, step35985⟩, True.intro⟩, step35986⟩, True.intro⟩, step35987⟩, True.intro⟩, step35988⟩, step35989⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35990 : Forces 17 181 13 [1,3,0,0,6,0,8,0,9,0,0,11,0,10,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b10b6629264b41ca92628f34618830c2),(4,p 0x8506b10b662925cb41ca90628f34618830c2),(12,p 0x8506b0eb662925ca41c990628f34518828c2),(8,p 0x84d6b0cb25a9254941c88e628b24418820c2),(4,p 0xd6b4cae529244841c78c62891c318818c2),(2,p 0x35ad2e529421080c63091c318818c2)] ?_
  decide +kernel

theorem step35991 : Forces 17 181 13 [1,3,12,0,6,0,8,0,9,0,0,11,0,10,5,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step35992 : Forces 17 181 13 [1,3,0,12,6,0,8,0,9,0,0,11,0,10,5,2] [] Required := by
  refine priced 10000 [(57,p 0x42835875b3149325a0e4c931441883c618830c2),(748,p 0x42835875b31492e520e4c8314398834518828c2),(57,p 0x4283586d931492e520e4c8314398834518828c2),(115,p 0x426b5865931492e520e44831439882c518828c2),(57,p 0x35ad32b94a49121071e318a1c318818c2)] ?_
  decide +kernel

theorem step35993 : Forces 17 181 13 [1,3,0,0,6,12,8,0,9,0,0,11,0,10,5,2] [] Required := by
  refine priced 10003 [(270,p 0x42835885f3549325a0e29061482913c718838c2),(90,p 0x42835885b3149325a0e290612828f34618830c2),(181,p 0x42835885b31492e520e290612828f34618830c2),(180,p 0x42835875931492a520e250612828f2c518828c2),(90,p 0x1ad6995ca52489083891c318818c2),(270,p 0x1ad69754a52442101c318818c2)] ?_
  decide +kernel

theorem step35994 : Forces 17 181 13 [1,3,0,0,6,0,8,12,9,0,0,11,0,10,5,2] [] Required := by
  refine priced 9999 [(444,p 0x42835885b314918a40b51ca92628f34618830c2),(445,p 0x4283586d9314916a40a51c990628d2c518828c2),(222,p 0x1ad697294a0c63091c318818c2)] ?_
  decide +kernel

theorem step59066 : Forces 17 181 14 [1,3,0,0,6,0,8,0,9,12,0,11,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41ca92628f34618830c2),(4,p 0x42835884d5a862d25cb41ca90628f34618830c2),(12,p 0x42835874d5a862d25ca41c990628f34518828c2),(8,p 0x426b5864c5a85ad254941c88e628b24418820c2),(4,p 0x35ad325ad444841c78c62891c318818c2),(2,p 0xd6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step59067 : Forces 17 181 14 [1,3,13,0,6,0,8,0,9,12,0,11,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step59068 : Forces 17 181 14 [1,3,0,13,6,0,8,0,9,12,0,11,0,10,5,2] [] Required := by
  refine priced 10003 [(78,p 0x2141ac3a6ad4316932620e54931441883c618830c2),(781,p 0x2141ac3a6ad431692e520e4c8314398834518828c2),(79,p 0x2135ac3262d431692e520e44731431882c518828c2),(156,p 0xd6b4c96b51121071e318a1c318818c2)] ?_
  decide +kernel

theorem step59069 : Forces 17 181 14 [1,3,0,0,6,13,8,0,9,12,0,11,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step59070 : Forces 17 181 14 [1,3,0,0,6,0,8,13,9,12,0,11,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step59071 : Forces 17 181 14 [1,3,0,0,6,0,8,0,9,12,13,11,0,10,5,2] [] Required := by
  refine priced 10000 [(317,p 0x2141ac20d5906a8735264c41ca9462913c718838c2),(318,p 0x8506b06b565ca41c990628f2c518828c2),(159,p 0x8506b06b565ca41c890628d2c518828c2)] ?_
  decide +kernel

theorem step59072 : Forces 17 181 14 [1,3,0,0,6,0,8,0,9,12,0,11,13,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41ca92628f34618830c2),(4,p 0x84d5a862d25cb41ca90628f34618830c2),(12,p 0x74d5a862d25ca41c990628f34518828c2),(8,p 0x64c5a85ad254941c88e628b24418820c2),(4,p 0x325ad444841c78c62891c318818c2),(2,p 0x5ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step35995 : Forces 17 181 13 [1,3,0,0,6,0,8,0,9,12,0,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step59066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59067⟩, step59068⟩, True.intro⟩, step59069⟩, True.intro⟩, step59070⟩, True.intro⟩, True.intro⟩, step59071⟩, True.intro⟩, step59072⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59073 : Forces 17 181 14 [1,3,0,0,6,0,8,0,9,0,12,11,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41ca92628f34618830c2),(4,p 0x42835841ab3662925cb41ca90628f34618830c2),(12,p 0x42835839ab3662925ca41c990628f34518828c2),(8,p 0x2135ac325a9254941c88e628b24418820c2),(4,p 0x35ad2e529244841c78c62891c318818c2),(2,p 0xd6b4529421080c63091c318818c2)] ?_
  decide +kernel

theorem step59074 : Forces 17 181 14 [1,3,13,0,6,0,8,0,9,0,12,11,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step59075 : Forces 17 181 14 [1,3,0,13,6,0,8,0,9,0,12,11,0,10,5,2] [] Required := by
  refine priced 84 [(1,p 0x2141ac20d59b314932620e54931441883c718838c2),(6,p 0x2141ac1cd59b31492e520e4c8314398834518828c2),(1,p 0x109ad61931492e520e44731431882c518828c2)] ?_
  decide +kernel

theorem step59076 : Forces 17 181 14 [1,3,0,0,6,13,8,0,9,0,12,11,0,10,5,2] [] Required := by
  refine priced 10003 [(741,p 0x2141ac20d59b31492e5a0e290612828f34618830c2),(185,p 0x1cd69729491084091c318818c2),(185,p 0x1729491084091c318818c2)] ?_
  decide +kernel

theorem step59077 : Forces 17 181 14 [1,3,0,0,6,0,8,13,9,0,12,11,0,10,5,2] [] Required := by
  refine priced 5002 [(69,p 0x2141ac20d59b314918a40c51ca9262913c618830c2),(138,p 0x2141ac20d59b314918a40b51ca92628f34618830c2),(69,p 0x2141ac1cd59b314916a40b51c990628f34518828c2),(69,p 0x2141ac1cd599314916a40b51c990628d2c518828c2),(69,p 0x2141ac1cd599314916a40a51c990628d2c518828c2),(172,p 0x6b5a294a0c63091c318818c2)] ?_
  decide +kernel

theorem step59078 : Forces 17 181 14 [1,3,0,0,6,0,8,0,9,13,12,11,0,10,5,2] [] Required := by
  refine priced 10000 [(270,p 0x2141ac20d5906a86b5264c41ca9462913c718838c2),(541,p 0x8506b073565ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step59079 : Forces 17 181 14 [1,3,0,0,6,0,8,0,9,0,12,11,13,10,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step35996 : Forces 17 181 13 [1,3,0,0,6,0,8,0,9,0,12,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step59073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59074⟩, step59075⟩, True.intro⟩, step59076⟩, True.intro⟩, step59077⟩, True.intro⟩, step59078⟩, True.intro⟩, True.intro⟩, step59079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35997 : Forces 17 181 13 [1,3,0,0,6,0,8,0,9,0,0,11,12,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x10b6629264b41ca92628f34618830c2),(4,p 0x10b662925cb41ca90628f34618830c2),(12,p 0xeb662925ca41c990628f34518828c2),(8,p 0xcb25a9254941c88e628b24418820c2),(4,p 0xcae529244841c78c62891c318818c2),(2,p 0x2e529421080c63091c318818c2)] ?_
  decide +kernel

theorem step17858 : Forces 17 181 12 [1,3,0,0,6,0,8,0,9,0,0,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step35990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35991⟩, step35992⟩, True.intro⟩, step35993⟩, True.intro⟩, step35994⟩, True.intro⟩, step35995⟩, step35996⟩, True.intro⟩, step35997⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17859 : Forces 17 181 12 [1,3,0,0,6,0,8,0,9,0,0,0,11,10,5,2] [] Required := by
  refine priced 9999 [(625,p 0x42eb662925ca41c990628f34518828c2),(208,p 0x3edae5a9254941c88e628d2c518828c2),(313,p 0x36cae5a9254941c78e628b1c318818c2),(312,p 0x36cae52924c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step7472 : Forces 17 181 11 [1,3,0,0,6,0,8,0,9,0,0,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step17851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17852⟩, step17853⟩, True.intro⟩, step17854⟩, True.intro⟩, step17855⟩, True.intro⟩, step17856⟩, step17857⟩, step17858⟩, step17859⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7473 : Forces 17 181 11 [1,3,0,0,6,0,8,0,0,9,0,0,0,0,5,2] [10] Required := by
  refine priced 282 [(4,p 0x430c309ab51964b41ca92628f34618830c2),(4,p 0x430c309ab5195cb41ca90628f34618830c2),(12,p 0x430c2e9ab5195ca41c990628f34518828c2),(8,p 0x430b6c98b51754941c88e628b24418820c2),(4,p 0x42db2c96b51544841c78c62891c318818c2),(2,p 0x10b6c96b59321080c63091c318818c2)] ?_
  decide +kernel

end Pure17L181
