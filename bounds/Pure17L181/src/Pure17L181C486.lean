import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42185 : Forces 17 181 13 [1,3,0,0,11,0,6,0,10,0,9,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41ca92628f34618830c2),(4,p 0x861418b3662925cb41ca90628f34618830c2),(12,p 0x861398b3662925ca41c990628f34518828c2),(8,p 0x85b318b325a9254941c88e628b24418820c2),(4,p 0x6d9318b2e529244841c78c62891c318818c2),(2,p 0x6cc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step42186 : Forces 17 181 13 [1,3,12,0,11,0,6,0,10,0,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step42187 : Forces 17 181 13 [1,3,0,12,11,0,6,0,10,0,9,0,0,8,5,2] [] Required := by
  refine priced 10005 [(76,p 0x430a0c59d35492e5a0e54931441883c718838c2),(606,p 0x4309cc59931492e520e4c831439882c518828c2),(76,p 0x4309ac59931492e520e4c831439882c518828c2),(303,p 0x42e9ac59931492a520e44731439882c518828c2),(378,p 0xa528318c)] ?_
  decide +kernel

theorem step42188 : Forces 17 181 13 [1,3,0,0,11,12,6,0,10,0,9,0,0,8,5,2] [] Required := by
  refine priced 10003 [(93,p 0x430a0c5a1394932620e2d061482913c718838c2),(555,p 0x430a0c59b31492e5a0e290612828f3c618830c2),(93,p 0x10b663165cb524992838b1c318818c2),(92,p 0x10b263165cb524990838b1c318818c2),(186,p 0xdb263165ca52489083891c318818c2),(92,p 0x366318294a1084091c318818c2)] ?_
  decide +kernel

theorem step42189 : Forces 17 181 13 [1,3,0,0,11,0,6,12,10,0,9,0,0,8,5,2] [] Required := by
  refine priced 10005 [(39,p 0x430a0c59b314918a40b51ca9262913c718838c2),(346,p 0x430a0c599314916a40b51c992628f2c518828c2),(193,p 0x4309ac599314916a40b51c990628f2c518828c2),(347,p 0x4309ac5992d4916a40b51c990628f2c518828c2),(250,p 0xdb263165ca52478c62891c318818c2),(232,p 0x366318294a0c63091c318818c2)] ?_
  decide +kernel

theorem step80387 : Forces 17 181 15 [1,3,0,0,11,0,6,0,10,12,9,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step80388 : Forces 17 181 15 [1,3,14,0,11,0,6,0,10,12,9,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step126708 : Forces 17 181 17 [1,3,0,14,11,0,6,0,10,12,9,0,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step126709 : Forces 17 181 17 [1,3,16,14,11,0,6,0,10,12,9,0,0,8,5,2] [] Required := by
  refine priced 10002 [(833,p 0x2174d62c631431892a4a0e4473143988),(834,p 0x85b318b18c515250722398a)] ?_
  decide +kernel

theorem step126710 : Forces 17 181 17 [1,3,0,14,11,16,6,0,10,12,9,0,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step126711 : Forces 17 181 17 [1,3,0,14,11,0,6,16,10,12,9,0,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step126712 : Forces 17 181 17 [1,3,0,14,11,0,6,0,10,12,9,16,0,8,5,2] [] Required := by
  refine collision 3 5 10 12 25 ?_
  decide +kernel

theorem step126713 : Forces 17 181 17 [1,3,0,14,11,0,6,0,10,12,9,0,16,8,5,2] [] Required := by
  refine collision 8 11 12 16 31 ?_
  decide +kernel

theorem step100468 : Forces 17 181 16 [1,3,0,14,11,0,6,0,10,12,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step126708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126709⟩, True.intro⟩, True.intro⟩, step126710⟩, True.intro⟩, step126711⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126712⟩, step126713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80389 : Forces 17 181 15 [1,3,0,14,11,0,6,0,10,12,9,0,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step100468
  decide +kernel

theorem step80390 : Forces 17 181 15 [1,3,0,0,11,14,6,0,10,12,9,0,0,8,5,2] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step80391 : Forces 17 181 15 [1,3,0,0,11,0,6,14,10,12,9,0,0,8,5,2] [] Required := by
  refine priced 10001 [(455,p 0x861398b1ac50c624a92628f34518828c2),(454,p 0x861398b18c50c624990628f2c518828c2),(455,p 0x1b318c0c63091c318818c2)] ?_
  decide +kernel

theorem step80392 : Forces 17 181 15 [1,3,0,0,11,0,6,0,10,12,9,14,0,8,5,2] [] Required := by
  refine priced 10001 [(280,p 0x2141ac20d5906a8735264c41cb9262913c718838c2),(349,p 0x10a0d60f6ac6b545cb41c990628f2c518828c2),(630,p 0x1ad69121070e630b1c318818c2),(140,p 0x6b5a21080e63091c318818c2),(349,p 0x1218c6)] ?_
  decide +kernel

theorem step80393 : Forces 17 181 15 [1,3,0,0,11,0,6,0,10,12,9,0,14,8,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step63936 : Forces 17 181 14 [1,3,0,0,11,0,6,0,10,12,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step80387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80388⟩, step80389⟩, True.intro⟩, step80390⟩, True.intro⟩, step80391⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80392⟩, step80393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42190 : Forces 17 181 13 [1,3,0,0,11,0,6,0,10,12,9,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step63936
  decide +kernel

theorem step80394 : Forces 17 181 15 [1,3,0,0,11,0,6,0,10,0,9,12,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41ca92628f34618830c2),(4,p 0x42835841ab3662925cb41ca90628f34618830c2),(12,p 0x42835839ab3662925ca41c990628f34518828c2),(8,p 0x2135ac325a9254941c88e628b24418820c2),(4,p 0x35ad2e529244841c78c62891c318818c2),(2,p 0xd6b4529421080c63091c318818c2)] ?_
  decide +kernel

theorem step80395 : Forces 17 181 15 [1,3,14,0,11,0,6,0,10,0,9,12,0,8,5,2] [] Required := by
  refine priced 11 [(1,p 0x2141ac1ed59931492e520e4c831478a41852082902),(1,p 0x294a1084063182108),(1,p 0xa528318c)] ?_
  decide +kernel

theorem step80396 : Forces 17 181 15 [1,3,0,14,11,0,6,0,10,0,9,12,0,8,5,2] [] Required := by
  refine priced 10004 [(205,p 0x2141ac20d59d354932620e54931441883c718838c2),(41,p 0x2141ac20d59b314932620e54931441883c718838c2),(492,p 0x2141ac1cd59931492e520e4c831439882c518828c2),(164,p 0x2141ac1ad59931492a520e44731439882c518828c2),(409,p 0xa52818c6)] ?_
  decide +kernel

theorem step80397 : Forces 17 181 15 [1,3,0,0,11,14,6,0,10,0,9,12,0,8,5,2] [] Required := by
  refine priced 9999 [(129,p 0x2141ac20d5a1394932620e2d061482933c718838c2),(258,p 0x2141ac20d59d354932620e29061282913c718838c2),(129,p 0x2141ac20d59b31492e5a0e250612828f34518828c2),(129,p 0x2141ac20d59931492e520e250610828f2c518828c2),(581,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step80398 : Forces 17 181 15 [1,3,0,0,11,0,6,14,10,0,9,12,0,8,5,2] [] Required := by
  refine priced 10002 [(83,p 0x2141ac20d59b314918a40c51ca9262913c618830c2),(330,p 0x2141ac20d599314916a40b51c992628f2c518828c2),(166,p 0x2141ac1ad599314916a40b51c990628f2c518828c2),(330,p 0x2141ac1ad599314916a40a51c990628f2c518828c2),(207,p 0x6b5a5ca52478c62891c318818c2),(289,p 0x6b5a294a0c63091c318818c2)] ?_
  decide +kernel

theorem step126714 : Forces 17 181 17 [1,3,0,0,11,0,6,0,10,14,9,12,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step154033 : Forces 17 181 18 [1,3,16,0,11,0,6,0,10,14,9,12,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step154034 : Forces 17 181 18 [1,3,16,17,11,0,6,0,10,14,9,12,0,8,5,2] [] Required := by
  refine collision 2 4 8 11 33 ?_
  decide +kernel

theorem step154035 : Forces 17 181 18 [1,3,16,0,11,17,6,0,10,14,9,12,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step154036 : Forces 17 181 18 [1,3,16,0,11,0,6,17,10,14,9,12,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step154037 : Forces 17 181 18 [1,3,16,0,11,0,6,0,10,14,9,12,17,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e54931478c41862083102),(4,p 0x2e5a0e54831478c41862083102),(12,p 0x2e520e4c831478c41852082902),(8,p 0x2a4a0e44731458841842082102),(4,p 0x22420e3c63142108),(2,p 0x1084063182108)] ?_
  decide +kernel

theorem step126715 : Forces 17 181 17 [1,3,16,0,11,0,6,0,10,14,9,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step154033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154034⟩, True.intro⟩, step154035⟩, True.intro⟩, step154036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126716 : Forces 17 181 17 [1,3,0,16,11,0,6,0,10,14,9,12,0,8,5,2] [] Required := by
  refine priced 9996 [(208,p 0x10a0d6106ac835435a932620e54931441883c718838c2),(625,p 0x42835839ab2e520e4c831439882c518828c2),(209,p 0x1ad69121071e318a1c318818c2)] ?_
  decide +kernel

theorem step126717 : Forces 17 181 17 [1,3,0,0,11,16,6,0,10,14,9,12,0,8,5,2] [] Required := by
  refine collision 4 7 8 11 33 ?_
  decide +kernel

theorem step126718 : Forces 17 181 17 [1,3,0,0,11,0,6,16,10,14,9,12,0,8,5,2] [] Required := by
  refine priced 10003 [(57,p 0x42835841ab20d50e6a4b9462913c718838c2),(199,p 0x2141ac20d58d6a8992628f2c518828c2),(656,p 0x10a0d60d6ac990628f2c518828c2),(484,p 0x35ad0e63091c318818c2)] ?_
  decide +kernel

theorem step126719 : Forces 17 181 17 [1,3,0,0,11,0,6,0,10,14,9,12,16,8,5,2] [] Required := by
  refine collision 8 10 12 14 24 ?_
  decide +kernel

theorem step100469 : Forces 17 181 16 [1,3,0,0,11,0,6,0,10,14,9,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step126714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126715⟩, step126716⟩, True.intro⟩, step126717⟩, True.intro⟩, step126718⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80399 : Forces 17 181 15 [1,3,0,0,11,0,6,0,10,14,9,12,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step100469
  decide +kernel

theorem step80400 : Forces 17 181 15 [1,3,0,0,11,0,6,0,10,0,9,12,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x36629264b41ca92628f34618830c2),(4,p 0x3662925cb41ca90628f34618830c2),(12,p 0x3662925ca41c990628f34518828c2),(8,p 0x325a9254941c88e628b24418820c2),(4,p 0x2e529244841c78c62891c318818c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step63937 : Forces 17 181 14 [1,3,0,0,11,0,6,0,10,0,9,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step80394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80395⟩, step80396⟩, True.intro⟩, step80397⟩, True.intro⟩, step80398⟩, True.intro⟩, step80399⟩, True.intro⟩, True.intro⟩, step80400⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42191 : Forces 17 181 13 [1,3,0,0,11,0,6,0,10,0,9,12,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step63937
  decide +kernel

theorem step42192 : Forces 17 181 13 [1,3,0,0,11,0,6,0,10,0,9,0,12,8,5,2] [] Required := by
  refine priced 9998 [(181,p 0x21418b3662925cb41c992628f3c618830c2),(350,p 0x21418b3662925cb41c990628f2c518828c2),(158,p 0x21398b325a925ca41c990628f2c518828c2),(226,p 0x1b318b2e5a924c941c78e628b2c418820c2),(497,p 0x19318b2e5a924c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step21934 : Forces 17 181 12 [1,3,0,0,11,0,6,0,10,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step42185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42186⟩, step42187⟩, True.intro⟩, step42188⟩, True.intro⟩, step42189⟩, True.intro⟩, step42190⟩, True.intro⟩, step42191⟩, step42192⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42193 : Forces 17 181 13 [1,3,0,0,0,11,6,0,10,0,9,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41c520c4cf34618830c2),(4,p 0x861418b3662925cb41c520c44f34618830c2),(12,p 0x861398b3662925ca41c4a0c44f34518828c2),(8,p 0x85b318b325a9254941c420c3cb24418820c2),(4,p 0x36c98c597294922420e3491c318818c2),(2,p 0xd98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step42194 : Forces 17 181 13 [1,3,12,0,0,11,6,0,10,0,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step80401 : Forces 17 181 15 [1,3,0,12,0,11,6,0,10,0,9,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step80402 : Forces 17 181 15 [1,3,14,12,0,11,6,0,10,0,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step80403 : Forces 17 181 15 [1,3,0,12,14,11,6,0,10,0,9,0,0,8,5,2] [] Required := by
  refine priced 10006 [(152,p 0x2185062cd98a4992d0714830941442083c718838c2),(151,p 0x2185062cd98a4972d0714830941442083c718838c2),(152,p 0x10c283166cc524b96838a4184a0a34618830c2),(303,p 0x10c283166cc524b96838a418420a34618830c2)] ?_
  decide +kernel

theorem step80404 : Forces 17 181 15 [1,3,0,12,0,11,6,14,10,0,9,0,0,8,5,2] [] Required := by
  refine priced 10003 [(81,p 0x2185062cd98a48c5205a8e2d462649483c718838c2),(651,p 0x10c2731664c5245a9029472239482c518828c2),(488,p 0x85b318b325a9229481e294824418820c2),(406,p 0x6318)] ?_
  decide +kernel

theorem step80405 : Forces 17 181 15 [1,3,0,12,0,11,6,0,10,14,9,0,0,8,5,2] [] Required := by
  refine priced 9996 [(370,p 0x2185062c8314358932620e2d062641483c718838c2),(371,p 0x10b66316318a2a4a0e21061e314824418820c2),(370,p 0x85b318b18c51325071e294824418820c2)] ?_
  decide +kernel

theorem step126720 : Forces 17 181 17 [1,3,0,12,0,11,6,0,10,0,9,14,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step126721 : Forces 17 181 17 [1,3,16,12,0,11,6,0,10,0,9,14,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a508420294a)] ?_
  decide +kernel

theorem step126722 : Forces 17 181 17 [1,3,0,12,16,11,6,0,10,0,9,14,0,8,5,2] [] Required := by
  refine priced 69 [(1,p 0x10a0d6106acd98a4992d0714830941442083c718838c2),(1,p 0x8506b083566cc524c96838a4184a0a34618830c2),(1,p 0x8506b083566cc524b96838a4184a0a34618830c2),(3,p 0x8506b0735664c524a948389418420a34518828c2)] ?_
  decide +kernel

theorem step126723 : Forces 17 181 17 [1,3,0,12,0,11,6,16,10,0,9,14,0,8,5,2] [] Required := by
  refine priced 51 [(1,p 0x10a0d6106acf9aa48c520628e2d462649483c718838c2),(2,p 0x8506b0735664c5245a9029472239482c518828c2),(3,p 0x109ad6192d491e294824418820c2)] ?_
  decide +kernel

theorem step126724 : Forces 17 181 17 [1,3,0,12,0,11,6,0,10,16,9,14,0,8,5,2] [] Required := by
  refine priced 9996 [(370,p 0x10a0d6106ac835435a932620e2d062641483c718838c2),(371,p 0x2135ac264a0e21061e314824418820c2),(370,p 0x2135ac264a0e21061e294824418820c2)] ?_
  decide +kernel

theorem step126725 : Forces 17 181 17 [1,3,0,12,0,11,6,0,10,0,9,14,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step100470 : Forces 17 181 16 [1,3,0,12,0,11,6,0,10,0,9,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step126720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126721⟩, True.intro⟩, step126722⟩, True.intro⟩, True.intro⟩, step126723⟩, True.intro⟩, step126724⟩, True.intro⟩, True.intro⟩, step126725⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80406 : Forces 17 181 15 [1,3,0,12,0,11,6,0,10,0,9,14,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step100470
  decide +kernel

theorem step80407 : Forces 17 181 15 [1,3,0,12,0,11,6,0,10,0,9,0,14,8,5,2] [] Required := by
  refine priced 10003 [(93,p 0x10a0c5a13549325a0e2d062a49483c718838c2),(185,p 0x10a0c59b31492e5a0e29062641482c518828c2),(92,p 0x109cc5992d492a4a0e25061e39482c518828c2),(1019,p 0xe9ac5972d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step63938 : Forces 17 181 14 [1,3,0,12,0,11,6,0,10,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step80401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80402⟩, True.intro⟩, step80403⟩, True.intro⟩, True.intro⟩, step80404⟩, True.intro⟩, step80405⟩, True.intro⟩, step80406⟩, step80407⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42195 : Forces 17 181 13 [1,3,0,12,0,11,6,0,10,0,9,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step63938
  decide +kernel

theorem step42196 : Forces 17 181 13 [1,3,0,0,12,11,6,0,10,0,9,0,0,8,5,2] [] Required := by
  refine priced 10003 [(93,p 0x430a0c5a1394932620e2d061482913c718838c2),(555,p 0x430a0c59b31492e5a0e290612828f3c618830c2),(93,p 0x10b663165cb524992838b1c318818c2),(92,p 0x10b263165cb524990838b1c318818c2),(186,p 0xdb263165ca52489083891c318818c2),(92,p 0x366318294a1084091c318818c2)] ?_
  decide +kernel

theorem step42197 : Forces 17 181 13 [1,3,0,0,0,11,6,12,10,0,9,0,0,8,5,2] [] Required := by
  refine priced 9999 [(78,p 0x430a0c59b314916a40b51c528c4d33c718838c2),(471,p 0x430a0c59b314916a40b51c528c4d12c518828c2),(78,p 0x430a0c599314916a40b51c528c4d12c518828c2),(210,p 0x10b6631664b52452903cb24418820c2),(209,p 0x6d9318b2e52923491c318818c2),(666,p 0x6cc63052942c91c318818c2)] ?_
  decide +kernel

theorem step42198 : Forces 17 181 13 [1,3,0,0,0,11,6,0,10,12,9,0,0,8,5,2] [] Required := by
  refine priced 51 [(1,p 0x430a0c590628731264c41c5a0c5533c718838c2),(1,p 0x430a0c5906286b1264b41c5a0c4d13c718838c2),(3,p 0x216cc62c63144c941c420c3cb24418820c2),(1,p 0x6cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step42199 : Forces 17 181 13 [1,3,0,0,0,11,6,0,10,0,9,12,0,8,5,2] [] Required := by
  refine priced 9999 [(314,p 0x42835841ab426a9264c41c5a0c4d13c718838c2),(63,p 0x42835841ab3a6a9264c41c5a0c4d13c718838c2),(252,p 0x42835841ab3262925ca41c4a0c44f2c518828c2),(377,p 0x6b5a294a22420e2c91c318818c2),(315,p 0x1ad68a52842102c91c318818c2),(377,p 0x2108)] ?_
  decide +kernel

theorem step42200 : Forces 17 181 13 [1,3,0,0,0,11,6,0,10,0,9,0,12,8,5,2] [] Required := by
  refine priced 10001 [(513,p 0x21418b3662925cb41c520c44f34618830c2),(128,p 0x21398b325a9254a41c4a0c3cf24418820c2),(256,p 0x1d318b2e5a924c941c4a0c3cd24418820c2),(129,p 0xd98c5972d49264a0e3cb1c318818c2),(384,p 0xc98c597294922420e3491c318818c2),(257,p 0xa5282108)] ?_
  decide +kernel

theorem step21935 : Forces 17 181 12 [1,3,0,0,0,11,6,0,10,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step42193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42194⟩, step42195⟩, step42196⟩, True.intro⟩, True.intro⟩, step42197⟩, True.intro⟩, step42198⟩, True.intro⟩, step42199⟩, step42200⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21936 : Forces 17 181 12 [1,3,0,0,0,0,6,11,10,0,9,0,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x861398b3262922d4816a39344f2c518828c2),(477,p 0x1b318c14a50d2c91c318818c2)] ?_
  decide +kernel

theorem step42201 : Forces 17 181 13 [1,3,0,0,0,0,6,0,10,11,9,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c9683954cf34618830c2),(4,p 0x861418b1ac50c624b96839544f34618830c2),(12,p 0x861398b1ac50c624b94839344f34518828c2),(8,p 0x42d98c58c628a9283913cb24418820c2),(4,p 0x1b64c62c890838f3491c318818c2),(2,p 0x1b318c10840d2c91c318818c2)] ?_
  decide +kernel

theorem step42202 : Forces 17 181 13 [1,3,12,0,0,0,6,0,10,11,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step80408 : Forces 17 181 15 [1,3,0,12,0,0,6,0,10,11,9,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41caa6394834618830c2),(4,p 0x430a0c58d62863125cb41caa2394834618830c2),(12,p 0x4309cc58d62863125ca41c9a2394834518828c2),(8,p 0x216cc62c631454941c89e294824418820c2),(4,p 0x36c98c59121071e314a1c318818c2),(2,p 0x36631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step80409 : Forces 17 181 15 [1,3,14,12,0,0,6,0,10,11,9,0,0,8,5,2] [] Required := by
  refine collision 0 4 8 11 30 ?_
  decide +kernel

theorem step126726 : Forces 17 181 17 [1,3,0,12,14,0,6,0,10,11,9,0,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step126727 : Forces 17 181 17 [1,3,16,12,14,0,6,0,10,11,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step126728 : Forces 17 181 17 [1,3,0,12,14,16,6,0,10,11,9,0,0,8,5,2] [] Required := by
  refine collision 4 6 8 11 30 ?_
  decide +kernel

theorem step126729 : Forces 17 181 17 [1,3,0,12,14,0,6,16,10,11,9,0,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 26 ?_
  decide +kernel

theorem step126730 : Forces 17 181 17 [1,3,0,12,14,0,6,0,10,11,9,16,0,8,5,2] [] Required := by
  refine priced 9998 [(325,p 0x10a0d6106ac835435a932620e54931441883c718838c2),(82,p 0x42835839ab2e5a0e4c831439882c518828c2),(27,p 0x42835839ab2e520e44731439882c518828c2),(81,p 0x42835835ab2e520e44731439882c518828c2),(379,p 0x42735835ab2e520e44731439882c518828c2)] ?_
  decide +kernel

theorem step126731 : Forces 17 181 17 [1,3,0,12,14,0,6,0,10,11,9,0,16,8,5,2] [] Required := by
  refine priced 10001 [(230,p 0x85062c83143989325a0e5ca31441883c718838c2),(345,p 0x84e62c6b1431892e5a0e4c831439882c518828c2),(574,p 0xd98c59325071e398a24418820c2)] ?_
  decide +kernel

theorem step100471 : Forces 17 181 16 [1,3,0,12,14,0,6,0,10,11,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step126726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126727⟩, True.intro⟩, True.intro⟩, step126728⟩, True.intro⟩, step126729⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126730⟩, step126731⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80410 : Forces 17 181 15 [1,3,0,12,14,0,6,0,10,11,9,0,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step100471
  decide +kernel

theorem step80411 : Forces 17 181 15 [1,3,0,12,0,14,6,0,10,11,9,0,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step80412 : Forces 17 181 15 [1,3,0,12,0,0,6,14,10,11,9,0,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step80413 : Forces 17 181 15 [1,3,0,12,0,0,6,0,10,11,9,14,0,8,5,2] [] Required := by
  refine priced 84 [(2,p 0x2141ac20d58f6a86b5264c41cba641483c718838c2),(5,p 0x8506b073565ca41c99e39482c518828c2),(2,p 0x1ad69121071e294a1c318818c2),(1,p 0x21081e294a1c318818c2)] ?_
  decide +kernel

theorem step80414 : Forces 17 181 15 [1,3,0,12,0,0,6,0,10,11,9,0,14,8,5,2] [] Required := by
  refine priced 10002 [(131,p 0x10a0c58e62863125ca41c9a239482c518828c2),(523,p 0x109cc58c62863125ca41c9a239482c518828c2),(130,p 0x109cc58c62863125ca41c99e39482c518828c2),(164,p 0x6cc62c631454941c89e314824418820c2),(163,p 0x3663164c941c79e314824418820c2),(164,p 0x3663164c941c79e294824418820c2)] ?_
  decide +kernel

theorem step63939 : Forces 17 181 14 [1,3,0,12,0,0,6,0,10,11,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step80408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80409⟩, True.intro⟩, step80410⟩, step80411⟩, True.intro⟩, step80412⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80413⟩, step80414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42203 : Forces 17 181 13 [1,3,0,12,0,0,6,0,10,11,9,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step63939
  decide +kernel

theorem step80415 : Forces 17 181 15 [1,3,0,0,12,0,6,0,10,11,9,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step80416 : Forces 17 181 15 [1,3,14,0,12,0,6,0,10,11,9,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step126732 : Forces 17 181 17 [1,3,0,14,12,0,6,0,10,11,9,0,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step126733 : Forces 17 181 17 [1,3,16,14,12,0,6,0,10,11,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step126734 : Forces 17 181 17 [1,3,0,14,12,16,6,0,10,11,9,0,0,8,5,2] [] Required := by
  refine priced 9996 [(370,p 0x10c28316418a1cc499310716830a4144a083c718838c2),(371,p 0x10b66316318a264a0e24418820c2),(370,p 0x10b26316318a264a0e24418820c2)] ?_
  decide +kernel

theorem step126735 : Forces 17 181 17 [1,3,0,14,12,0,6,16,10,11,9,0,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 26 ?_
  decide +kernel

theorem step126736 : Forces 17 181 17 [1,3,0,14,12,0,6,0,10,11,9,16,0,8,5,2] [] Required := by
  refine priced 9999 [(270,p 0x10a0d6106ac835439a932620e5ca31441883c718838c2),(631,p 0x427b5835ab2e520e44731439882c518828c2),(90,p 0x1ad688420398c1c318818c2)] ?_
  decide +kernel

theorem step126737 : Forces 17 181 17 [1,3,0,14,12,0,6,0,10,11,9,0,16,8,5,2] [] Required := by
  refine priced 10001 [(230,p 0x85062c83143989325a0e5ca31441883c718838c2),(345,p 0x84e62c6b1431892e5a0e4c831439882c518828c2),(574,p 0xd98c59325071e398a24418820c2)] ?_
  decide +kernel

theorem step100472 : Forces 17 181 16 [1,3,0,14,12,0,6,0,10,11,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step126732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126733⟩, True.intro⟩, True.intro⟩, step126734⟩, True.intro⟩, step126735⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126736⟩, step126737⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80417 : Forces 17 181 15 [1,3,0,14,12,0,6,0,10,11,9,0,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step100472
  decide +kernel

theorem step80418 : Forces 17 181 15 [1,3,0,0,12,14,6,0,10,11,9,0,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step80419 : Forces 17 181 15 [1,3,0,0,12,0,6,14,10,11,9,0,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step80420 : Forces 17 181 15 [1,3,0,0,12,0,6,0,10,11,9,14,0,8,5,2] [] Required := by
  refine priced 10001 [(280,p 0x2141ac20d5906a8735264c41cb9262913c718838c2),(349,p 0x10a0d60f6ac6b545cb41c990628f2c518828c2),(630,p 0x1ad69121070e630b1c318818c2),(140,p 0x6b5a21080e63091c318818c2),(349,p 0x1218c6)] ?_
  decide +kernel

theorem step80421 : Forces 17 181 15 [1,3,0,0,12,0,6,0,10,11,9,0,14,8,5,2] [] Required := by
  refine priced 10003 [(435,p 0x10a0c58e62863125cb41c990628f2c518828c2),(507,p 0x3663164c941c78e628b24418820c2),(145,p 0x3663164c941c78e628b1c318818c2),(217,p 0x3663164c841c78e628b1c318818c2),(653,p 0x3263164c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step63940 : Forces 17 181 14 [1,3,0,0,12,0,6,0,10,11,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step80415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80416⟩, step80417⟩, True.intro⟩, step80418⟩, True.intro⟩, step80419⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80420⟩, step80421⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42204 : Forces 17 181 13 [1,3,0,0,12,0,6,0,10,11,9,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step63940
  decide +kernel

theorem step42205 : Forces 17 181 13 [1,3,0,0,0,12,6,0,10,11,9,0,0,8,5,2] [] Required := by
  refine priced 51 [(1,p 0x430a0c590628731264c41c5a0c5533c718838c2),(1,p 0x430a0c5906286b1264b41c5a0c4d13c718838c2),(3,p 0x216cc62c63144c941c420c3cb24418820c2),(1,p 0x6cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step42206 : Forces 17 181 13 [1,3,0,0,0,0,6,12,10,11,9,0,0,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x2185062c6b14318918c4154cf34618830c2),(4,p 0x10c28316358a18c49544f34618830c2),(12,p 0x10c27316358a18c49344f34518828c2),(8,p 0x85b318b18c5113cb24418820c2),(4,p 0x36c98c58f3491c318818c2),(2,p 0xd98c60d2c91c318818c2)] ?_
  decide +kernel

theorem step42207 : Forces 17 181 13 [1,3,0,0,0,0,6,0,10,11,9,12,0,8,5,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step42208 : Forces 17 181 13 [1,3,0,0,0,0,6,0,10,11,9,0,12,8,5,2] [] Required := by
  refine collision 9 11 12 14 20 ?_
  decide +kernel

theorem step21937 : Forces 17 181 12 [1,3,0,0,0,0,6,0,10,11,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step42201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42202⟩, step42203⟩, step42204⟩, step42205⟩, True.intro⟩, step42206⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42207⟩, step42208⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42209 : Forces 17 181 13 [1,3,0,0,0,0,6,0,10,0,9,11,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c9683954cf34618830c2),(4,p 0x8506b083566cc524b96839544f34618830c2),(12,p 0x8506b073566cc524b94839344f34518828c2),(8,p 0x426b5864b524a9283913cb24418820c2),(4,p 0x6b5a5ca524890838f3491c318818c2),(2,p 0x6b5a294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step42210 : Forces 17 181 13 [1,3,12,0,0,0,6,0,10,0,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step80422 : Forces 17 181 15 [1,3,0,12,0,0,6,0,10,0,9,11,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41caa6394834618830c2),(4,p 0x42835841ab3662925cb41caa2394834618830c2),(12,p 0x42835839ab3662925ca41c9a2394834518828c2),(8,p 0x2135ac325a9254941c89e294824418820c2),(4,p 0xd6b4b94a49121071e314a1c318818c2),(2,p 0xd6b4529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step80423 : Forces 17 181 15 [1,3,14,12,0,0,6,0,10,0,9,11,0,8,5,2] [] Required := by
  refine priced 10000 [(952,p 0x2141ac1cd59931492a520e4cf1ca40a51852882942),(477,p 0x35ad2e52924c941c7962948),(476,p 0x529421081a294a),(476,p 0xa528318c),(476,p 0x318c)] ?_
  decide +kernel

theorem step80424 : Forces 17 181 15 [1,3,0,12,14,0,6,0,10,0,9,11,0,8,5,2] [] Required := by
  refine priced 10004 [(205,p 0x2141ac20d59d354932620e54931441883c718838c2),(41,p 0x2141ac20d59b314932620e54931441883c718838c2),(492,p 0x2141ac1cd59931492e520e4c831439882c518828c2),(164,p 0x2141ac1ad59931492a520e44731439882c518828c2),(409,p 0xa52818c6)] ?_
  decide +kernel

theorem step80425 : Forces 17 181 15 [1,3,0,12,0,14,6,0,10,0,9,11,0,8,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step80426 : Forces 17 181 15 [1,3,0,12,0,0,6,14,10,0,9,11,0,8,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step80427 : Forces 17 181 15 [1,3,0,12,0,0,6,0,10,14,9,11,0,8,5,2] [] Required := by
  refine priced 84 [(2,p 0x2141ac20d58f6a86b5264c41cba641483c718838c2),(5,p 0x8506b073565ca41c99e39482c518828c2),(2,p 0x1ad69121071e294a1c318818c2),(1,p 0x21081e294a1c318818c2)] ?_
  decide +kernel

theorem step80428 : Forces 17 181 15 [1,3,0,12,0,0,6,0,10,0,9,11,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x36629264b41caa6394834618830c2),(4,p 0x3662925cb41caa2394834618830c2),(12,p 0x3662925ca41c9a2394834518828c2),(8,p 0x325a9254941c89e294824418820c2),(4,p 0xb94a49121071e314a1c318818c2),(2,p 0x529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step63941 : Forces 17 181 14 [1,3,0,12,0,0,6,0,10,0,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step80422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80423⟩, True.intro⟩, step80424⟩, step80425⟩, True.intro⟩, step80426⟩, True.intro⟩, step80427⟩, True.intro⟩, True.intro⟩, step80428⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42211 : Forces 17 181 13 [1,3,0,12,0,0,6,0,10,0,9,11,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step63941
  decide +kernel

theorem step42212 : Forces 17 181 13 [1,3,0,0,12,0,6,0,10,0,9,11,0,8,5,2] [] Required := by
  refine priced 9996 [(256,p 0x42835841ab426a9264c41cb9262913c718838c2),(513,p 0x4283583dab3262925ca41c990628f2c518828c2),(513,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step42213 : Forces 17 181 13 [1,3,0,0,0,12,6,0,10,0,9,11,0,8,5,2] [] Required := by
  refine priced 9999 [(314,p 0x42835841ab426a9264c41c5a0c4d13c718838c2),(63,p 0x42835841ab3a6a9264c41c5a0c4d13c718838c2),(252,p 0x42835841ab3262925ca41c4a0c44f2c518828c2),(377,p 0x6b5a294a22420e2c91c318818c2),(315,p 0x1ad68a52842102c91c318818c2),(377,p 0x2108)] ?_
  decide +kernel

theorem step42214 : Forces 17 181 13 [1,3,0,0,0,0,6,12,10,0,9,11,0,8,5,2] [] Required := by
  refine priced 10004 [(180,p 0x42835841ab366292314818a3954cf34618830c2),(361,p 0x42835841ab366292314816a3954cf34618830c2),(180,p 0x42835841ab366292314816a39344f2c518828c2),(630,p 0x35ad14a50d2c91c318818c2)] ?_
  decide +kernel

theorem step42215 : Forces 17 181 13 [1,3,0,0,0,0,6,0,10,12,9,11,0,8,5,2] [] Required := by
  refine priced 9996 [(256,p 0x42835841ab20d50e6a4c9883974d13c718838c2),(513,p 0x10a0d60e6acb9483933cf2c518828c2),(257,p 0xd6b4990838f2c91c318818c2),(256,p 0x10840f2c91c318818c2)] ?_
  decide +kernel

theorem step42216 : Forces 17 181 13 [1,3,0,0,0,0,6,0,10,0,9,11,12,8,5,2] [] Required := by
  refine collision 10 12 12 14 20 ?_
  decide +kernel

theorem step21938 : Forces 17 181 12 [1,3,0,0,0,0,6,0,10,0,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step42209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42210⟩, step42211⟩, step42212⟩, step42213⟩, True.intro⟩, step42214⟩, True.intro⟩, step42215⟩, True.intro⟩, True.intro⟩, step42216⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21939 : Forces 17 181 12 [1,3,0,0,0,0,6,0,10,0,9,0,11,8,5,2] [] Required := by
  refine priced 10000 [(222,p 0x4283166cc524b94839344f2c518828c2),(445,p 0x3e6b1664b524a9283913cb24418820c2),(222,p 0x3e6b165cb52499283913cb24418820c2),(444,p 0x3663165cb52499283913cb24418820c2),(445,p 0x3663165cb524992838f3cb1c318818c2),(666,p 0xa5286962108)] ?_
  decide +kernel

end Pure17L181
