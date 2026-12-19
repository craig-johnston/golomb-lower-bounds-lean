import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step41921 : Forces 17 181 13 [1,3,0,0,11,0,6,0,9,0,10,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41ca92628f34618830c2),(4,p 0x861418b3662925cb41ca90628f34618830c2),(12,p 0x861398b3662925ca41c990628f34518828c2),(8,p 0x85b318b325a9254941c88e628b24418820c2),(4,p 0x6d9318b2e529244841c78c62891c318818c2),(2,p 0x6cc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step41922 : Forces 17 181 13 [1,3,12,0,11,0,6,0,9,0,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step41923 : Forces 17 181 13 [1,3,0,12,11,0,6,0,9,0,10,0,0,8,5,2] [] Required := by
  refine priced 10003 [(167,p 0x430a0c59d3549325a0e54931441883c718838c2),(583,p 0x4309cc59931492e520e4c831439882c518828c2),(83,p 0x42e9ac59931492e520e44731439882c518828c2),(125,p 0x42e9ac5992d492a4a0e44731439882c518828c2),(42,p 0x42d98c5992d492a4a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step41924 : Forces 17 181 13 [1,3,0,0,11,12,6,0,9,0,10,0,0,8,5,2] [] Required := by
  refine priced 10003 [(93,p 0x430a0c5a1394932620e2d061482913c718838c2),(555,p 0x430a0c59b31492e5a0e290612828f3c618830c2),(93,p 0x10b663165cb524992838b1c318818c2),(92,p 0x10b263165cb524990838b1c318818c2),(186,p 0xdb263165ca52489083891c318818c2),(92,p 0x366318294a1084091c318818c2)] ?_
  decide +kernel

theorem step41925 : Forces 17 181 13 [1,3,0,0,11,0,6,12,9,0,10,0,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x4309cc599314916a40b51c992628f2c518828c2),(477,p 0x366318294a0c63091c318818c2)] ?_
  decide +kernel

theorem step80079 : Forces 17 181 15 [1,3,0,0,11,0,6,0,9,12,10,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step80080 : Forces 17 181 15 [1,3,14,0,11,0,6,0,9,12,10,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step126564 : Forces 17 181 17 [1,3,0,14,11,0,6,0,9,12,10,0,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step126565 : Forces 17 181 17 [1,3,16,14,11,0,6,0,9,12,10,0,0,8,5,2] [] Required := by
  refine priced 10002 [(833,p 0x2174d62c631431892a4a0e4473143988),(834,p 0x85b318b18c515250722398a)] ?_
  decide +kernel

theorem step126566 : Forces 17 181 17 [1,3,0,14,11,16,6,0,9,12,10,0,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step126567 : Forces 17 181 17 [1,3,0,14,11,0,6,16,9,12,10,0,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step126568 : Forces 17 181 17 [1,3,0,14,11,0,6,0,9,12,10,16,0,8,5,2] [] Required := by
  refine priced 51 [(1,p 0x10a0d6106ac835439a932620e5ca31449883c718838c2),(2,p 0x42835835ab2e520e4c731439882c518828c2),(1,p 0x427b5835ab2a520e44731439882c518828c2),(1,p 0x42735835ab2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step126569 : Forces 17 181 17 [1,3,0,14,11,0,6,0,9,12,10,0,16,8,5,2] [] Required := by
  refine collision 8 11 12 16 31 ?_
  decide +kernel

theorem step100444 : Forces 17 181 16 [1,3,0,14,11,0,6,0,9,12,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step126564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126565⟩, True.intro⟩, True.intro⟩, step126566⟩, True.intro⟩, step126567⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126568⟩, step126569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80081 : Forces 17 181 15 [1,3,0,14,11,0,6,0,9,12,10,0,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step100444
  decide +kernel

theorem step80082 : Forces 17 181 15 [1,3,0,0,11,14,6,0,9,12,10,0,0,8,5,2] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step80083 : Forces 17 181 15 [1,3,0,0,11,0,6,14,9,12,10,0,0,8,5,2] [] Required := by
  refine priced 10001 [(455,p 0x861398b1ac50c624a92628f34518828c2),(454,p 0x861398b18c50c624990628f2c518828c2),(455,p 0x1b318c0c63091c318818c2)] ?_
  decide +kernel

theorem step126570 : Forces 17 181 17 [1,3,0,0,11,0,6,0,9,12,10,14,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step126571 : Forces 17 181 17 [1,3,16,0,11,0,6,0,9,12,10,14,0,8,5,2] [] Required := by
  refine priced 10004 [(435,p 0x42835839ab2e5a0e4c831478a41852082902),(435,p 0x42835839ab2e520e4c731478a41852082902),(1304,p 0x35ad1084073182108)] ?_
  decide +kernel

theorem step153995 : Forces 17 181 18 [1,3,0,16,11,0,6,0,9,12,10,14,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e549314398834618830c2),(4,p 0x8506b0835635aa2e5a0e548314398834618830c2),(12,p 0x8506b0735635aa2e520e4c8314398834518828c2),(8,p 0x109ad615250722398a24418820c2),(4,p 0x1ad69121071e318a1c318818c2),(2,p 0x1ad688420318c1c318818c2)] ?_
  decide +kernel

theorem step153996 : Forces 17 181 18 [1,3,17,16,11,0,6,0,9,12,10,14,0,8,5,2] [] Required := by
  refine collision 1 4 9 12 36 ?_
  decide +kernel

theorem step153997 : Forces 17 181 18 [1,3,0,16,11,17,6,0,9,12,10,14,0,8,5,2] [] Required := by
  refine priced 18 [(1,p 0x8506b0835641aa1cd499310716830a41442083c718838c2)] ?_
  decide +kernel

theorem step153998 : Forces 17 181 18 [1,3,0,16,11,0,6,17,9,12,10,14,0,8,5,2] [] Required := by
  refine priced 5002 [(435,p 0x10a0d60e6ac6b544c8314398834518828c2),(217,p 0x35ad1e318a1c318818c2)] ?_
  decide +kernel

theorem step153999 : Forces 17 181 18 [1,3,0,16,11,0,6,0,9,12,10,14,17,8,5,2] [] Required := by
  refine collision 8 11 11 13 31 ?_
  decide +kernel

theorem step126572 : Forces 17 181 17 [1,3,0,16,11,0,6,0,9,12,10,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step153995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153996⟩, True.intro⟩, True.intro⟩, step153997⟩, True.intro⟩, step153998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153999⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126573 : Forces 17 181 17 [1,3,0,0,11,16,6,0,9,12,10,14,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step126574 : Forces 17 181 17 [1,3,0,0,11,0,6,16,9,12,10,14,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step126575 : Forces 17 181 17 [1,3,0,0,11,0,6,0,9,12,10,14,16,8,5,2] [] Required := by
  refine collision 8 11 12 16 31 ?_
  decide +kernel

theorem step100445 : Forces 17 181 16 [1,3,0,0,11,0,6,0,9,12,10,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step126570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126571⟩, step126572⟩, True.intro⟩, step126573⟩, True.intro⟩, step126574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126575⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80084 : Forces 17 181 15 [1,3,0,0,11,0,6,0,9,12,10,14,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step100445
  decide +kernel

theorem step80085 : Forces 17 181 15 [1,3,0,0,11,0,6,0,9,12,10,0,14,8,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step63892 : Forces 17 181 14 [1,3,0,0,11,0,6,0,9,12,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step80079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80080⟩, step80081⟩, True.intro⟩, step80082⟩, True.intro⟩, step80083⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80084⟩, step80085⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41926 : Forces 17 181 13 [1,3,0,0,11,0,6,0,9,12,10,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step63892
  decide +kernel

theorem step80086 : Forces 17 181 15 [1,3,0,0,11,0,6,0,9,0,10,12,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41ca92628f34618830c2),(4,p 0x42835841ab3662925cb41ca90628f34618830c2),(12,p 0x42835839ab3662925ca41c990628f34518828c2),(8,p 0x2135ac325a9254941c88e628b24418820c2),(4,p 0x35ad2e529244841c78c62891c318818c2),(2,p 0xd6b4529421080c63091c318818c2)] ?_
  decide +kernel

theorem step80087 : Forces 17 181 15 [1,3,14,0,11,0,6,0,9,0,10,12,0,8,5,2] [] Required := by
  refine priced 11 [(1,p 0x2141ac1ed59931492e520e4c831478a41852082902),(1,p 0x294a1084063182108),(1,p 0xa528318c)] ?_
  decide +kernel

theorem step80088 : Forces 17 181 15 [1,3,0,14,11,0,6,0,9,0,10,12,0,8,5,2] [] Required := by
  refine priced 10004 [(205,p 0x2141ac20d59d354932620e54931441883c718838c2),(41,p 0x2141ac20d59b314932620e54931441883c718838c2),(492,p 0x2141ac1cd59931492e520e4c831439882c518828c2),(164,p 0x2141ac1ad59931492a520e44731439882c518828c2),(409,p 0xa52818c6)] ?_
  decide +kernel

theorem step126576 : Forces 17 181 17 [1,3,0,0,11,14,6,0,9,0,10,12,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(4,p 0x2141ac20d59b31492e5a0e290610828f34618830c2),(12,p 0x2141ac1cd59b31492e520e250610828f34518828c2),(8,p 0x84d6b0c96a495250710830b24418820c2),(4,p 0x6b5a5ca52489083891c318818c2),(2,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step126577 : Forces 17 181 17 [1,3,16,0,11,14,6,0,9,0,10,12,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step126578 : Forces 17 181 17 [1,3,0,16,11,14,6,0,9,0,10,12,0,8,5,2] [] Required := by
  refine priced 69 [(1,p 0x10a0d6106acd98a4992d0714830941442083c718838c2),(1,p 0x8506b083566cc524c96838a4184a0a34618830c2),(1,p 0x8506b083566cc524b96838a4184a0a34618830c2),(3,p 0x8506b0735664c524a948389418420a34518828c2)] ?_
  decide +kernel

theorem step126579 : Forces 17 181 17 [1,3,0,0,11,14,6,16,9,0,10,12,0,8,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step126580 : Forces 17 181 17 [1,3,0,0,11,14,6,0,9,16,10,12,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step126581 : Forces 17 181 17 [1,3,0,0,11,14,6,0,9,0,10,12,16,8,5,2] [] Required := by
  refine collision 4 7 12 16 31 ?_
  decide +kernel

theorem step100446 : Forces 17 181 16 [1,3,0,0,11,14,6,0,9,0,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step126576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126577⟩, step126578⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126579⟩, True.intro⟩, step126580⟩, True.intro⟩, True.intro⟩, step126581⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80089 : Forces 17 181 15 [1,3,0,0,11,14,6,0,9,0,10,12,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step100446
  decide +kernel

theorem step80090 : Forces 17 181 15 [1,3,0,0,11,0,6,14,9,0,10,12,0,8,5,2] [] Required := by
  refine priced 10002 [(83,p 0x2141ac20d59b314918a40c51ca9262913c618830c2),(330,p 0x2141ac20d599314916a40b51c992628f2c518828c2),(166,p 0x2141ac1ad599314916a40b51c990628f2c518828c2),(330,p 0x2141ac1ad599314916a40a51c990628f2c518828c2),(207,p 0x6b5a5ca52478c62891c318818c2),(289,p 0x6b5a294a0c63091c318818c2)] ?_
  decide +kernel

theorem step126582 : Forces 17 181 17 [1,3,0,0,11,0,6,0,9,14,10,12,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step154000 : Forces 17 181 18 [1,3,16,0,11,0,6,0,9,14,10,12,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step154001 : Forces 17 181 18 [1,3,16,17,11,0,6,0,9,14,10,12,0,8,5,2] [] Required := by
  refine collision 1 4 9 12 36 ?_
  decide +kernel

theorem step154002 : Forces 17 181 18 [1,3,16,0,11,17,6,0,9,14,10,12,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step154003 : Forces 17 181 18 [1,3,16,0,11,0,6,17,9,14,10,12,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step154004 : Forces 17 181 18 [1,3,16,0,11,0,6,0,9,14,10,12,17,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e54931478c41862083102),(4,p 0x2e5a0e54831478c41862083102),(12,p 0x2e520e4c831478c41852082902),(8,p 0x2a4a0e44731458841842082102),(4,p 0x22420e3c63142108),(2,p 0x1084063182108)] ?_
  decide +kernel

theorem step126583 : Forces 17 181 17 [1,3,16,0,11,0,6,0,9,14,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step154000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154001⟩, True.intro⟩, step154002⟩, True.intro⟩, step154003⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154004⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126584 : Forces 17 181 17 [1,3,0,16,11,0,6,0,9,14,10,12,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0x42835839ab2e520e4c831439882c518828c2),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step126585 : Forces 17 181 17 [1,3,0,0,11,16,6,0,9,14,10,12,0,8,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step126586 : Forces 17 181 17 [1,3,0,0,11,0,6,16,9,14,10,12,0,8,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step126587 : Forces 17 181 17 [1,3,0,0,11,0,6,0,9,14,10,12,16,8,5,2] [] Required := by
  refine collision 9 11 12 14 24 ?_
  decide +kernel

theorem step100447 : Forces 17 181 16 [1,3,0,0,11,0,6,0,9,14,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step126582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126583⟩, step126584⟩, True.intro⟩, step126585⟩, True.intro⟩, step126586⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126587⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80091 : Forces 17 181 15 [1,3,0,0,11,0,6,0,9,14,10,12,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step100447
  decide +kernel

theorem step80092 : Forces 17 181 15 [1,3,0,0,11,0,6,0,9,0,10,12,14,8,5,2] [] Required := by
  refine collision 10 12 12 14 22 ?_
  decide +kernel

theorem step63893 : Forces 17 181 14 [1,3,0,0,11,0,6,0,9,0,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step80086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80087⟩, step80088⟩, True.intro⟩, step80089⟩, True.intro⟩, step80090⟩, True.intro⟩, step80091⟩, True.intro⟩, True.intro⟩, step80092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41927 : Forces 17 181 13 [1,3,0,0,11,0,6,0,9,0,10,12,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step63893
  decide +kernel

theorem step41928 : Forces 17 181 13 [1,3,0,0,11,0,6,0,9,0,10,0,12,8,5,2] [] Required := by
  refine priced 9998 [(181,p 0x21418b3662925cb41c992628f3c618830c2),(350,p 0x21418b3662925cb41c990628f2c518828c2),(158,p 0x21398b325a925ca41c990628f2c518828c2),(226,p 0x1b318b2e5a924c941c78e628b2c418820c2),(497,p 0x19318b2e5a924c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step21826 : Forces 17 181 12 [1,3,0,0,11,0,6,0,9,0,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step41921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41922⟩, step41923⟩, True.intro⟩, step41924⟩, True.intro⟩, step41925⟩, True.intro⟩, step41926⟩, True.intro⟩, step41927⟩, step41928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41929 : Forces 17 181 13 [1,3,0,0,0,11,6,0,9,0,10,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41c520c4cf34618830c2),(4,p 0x861418b3662925cb41c520c44f34618830c2),(12,p 0x861398b3662925ca41c4a0c44f34518828c2),(8,p 0x85b318b325a9254941c420c3cb24418820c2),(4,p 0x36c98c597294922420e3491c318818c2),(2,p 0xd98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step41930 : Forces 17 181 13 [1,3,12,0,0,11,6,0,9,0,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step80093 : Forces 17 181 15 [1,3,0,12,0,11,6,0,9,0,10,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step80094 : Forces 17 181 15 [1,3,14,12,0,11,6,0,9,0,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step80095 : Forces 17 181 15 [1,3,0,12,14,11,6,0,9,0,10,0,0,8,5,2] [] Required := by
  refine priced 10006 [(152,p 0x2185062cd98a4992d0714830941442083c718838c2),(151,p 0x2185062cd98a4972d0714830941442083c718838c2),(152,p 0x10c283166cc524b96838a4184a0a34618830c2),(303,p 0x10c283166cc524b96838a418420a34618830c2)] ?_
  decide +kernel

theorem step80096 : Forces 17 181 15 [1,3,0,12,0,11,6,14,9,0,10,0,0,8,5,2] [] Required := by
  refine priced 10003 [(81,p 0x2185062cd98a48c5205a8e2d462649483c718838c2),(651,p 0x10c2731664c5245a9029472239482c518828c2),(488,p 0x85b318b325a9229481e294824418820c2),(406,p 0x6318)] ?_
  decide +kernel

theorem step80097 : Forces 17 181 15 [1,3,0,12,0,11,6,0,9,14,10,0,0,8,5,2] [] Required := by
  refine priced 10003 [(324,p 0x2185062c8314358932620e2d062641483c718838c2),(32,p 0x2185062c731431892e520e25061e39482c518828c2),(162,p 0x10b66316318a2a4a0e21061e314824418820c2),(485,p 0x10b66316318a264a0e21061e314824418820c2),(162,p 0x10b66316318a264a0e21061e294824418820c2),(162,p 0x6318)] ?_
  decide +kernel

theorem step126588 : Forces 17 181 17 [1,3,0,12,0,11,6,0,9,0,10,14,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step126589 : Forces 17 181 17 [1,3,16,12,0,11,6,0,9,0,10,14,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a508420294a)] ?_
  decide +kernel

theorem step126590 : Forces 17 181 17 [1,3,0,12,16,11,6,0,9,0,10,14,0,8,5,2] [] Required := by
  refine priced 42 [(1,p 0x10a0d6106ace9aa49931071683094144a083c718838c2),(3,p 0x42835835ab32629254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step126591 : Forces 17 181 17 [1,3,0,12,0,11,6,16,9,0,10,14,0,8,5,2] [] Required := by
  refine priced 10007 [(323,p 0x10a0d6106ace9aa48c520628e2d462649483c718838c2),(430,p 0x42735835ab325a9229481e314824418820c2),(107,p 0x2135ac325a9229481e294824418820c2),(323,p 0x109ad6172d491e294824418820c2)] ?_
  decide +kernel

theorem step171580 : Forces 17 181 19 [1,3,0,12,0,11,6,0,9,16,10,14,0,8,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step176858 : Forces 17 181 20 [1,3,18,12,0,11,6,0,9,16,10,14,0,8,5,2] [19] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad5192d071483131ca40c51862883142),(4,p 0x42835841ab1ad5172d071483111ca40c51862883142),(12,p 0x42835839ab1ad51729071283111ca40c51852882942),(8,p 0x2135ac2a4a0e21061e2948),(4,p 0x6b5a44841c314a),(2,p 0x1ad688420294a)] ?_
  decide +kernel

theorem step176859 : Forces 17 181 20 [1,3,18,12,19,11,6,0,9,16,10,14,0,8,5,2] [] Required := by
  refine collision 2 5 8 12 49 ?_
  decide +kernel

theorem step176860 : Forces 17 181 20 [1,3,18,12,0,11,6,19,9,16,10,14,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step176861 : Forces 17 181 20 [1,3,18,12,0,11,6,0,9,16,10,14,19,8,5,2] [] Required := by
  refine collision 0 4 12 16 34 ?_
  decide +kernel

theorem step171581 : Forces 17 181 19 [1,3,18,12,0,11,6,0,9,16,10,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step176858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176859⟩, True.intro⟩, True.intro⟩, step176860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176861⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171582 : Forces 17 181 19 [1,3,0,12,18,11,6,0,9,16,10,14,0,8,5,2] [] Required := by
  refine collision 4 7 8 11 35 ?_
  decide +kernel

theorem step171583 : Forces 17 181 19 [1,3,0,12,0,11,6,18,9,16,10,14,0,8,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step171584 : Forces 17 181 19 [1,3,0,12,0,11,6,0,9,16,10,14,18,8,5,2] [] Required := by
  refine collision 9 11 12 14 26 ?_
  decide +kernel

theorem step154005 : Forces 17 181 18 [1,3,0,12,0,11,6,0,9,16,10,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step171580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171581⟩, True.intro⟩, step171582⟩, True.intro⟩, True.intro⟩, step171583⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171584⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126592 : Forces 17 181 17 [1,3,0,12,0,11,6,0,9,16,10,14,0,8,5,2] [] Required := by
  refine advance 5 7 ?_ step154005
  decide +kernel

theorem step126593 : Forces 17 181 17 [1,3,0,12,0,11,6,0,9,0,10,14,16,8,5,2] [] Required := by
  refine collision 10 12 12 14 24 ?_
  decide +kernel

theorem step100448 : Forces 17 181 16 [1,3,0,12,0,11,6,0,9,0,10,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step126588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126589⟩, True.intro⟩, step126590⟩, True.intro⟩, True.intro⟩, step126591⟩, True.intro⟩, step126592⟩, True.intro⟩, True.intro⟩, step126593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80098 : Forces 17 181 15 [1,3,0,12,0,11,6,0,9,0,10,14,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step100448
  decide +kernel

theorem step80099 : Forces 17 181 15 [1,3,0,12,0,11,6,0,9,0,10,0,14,8,5,2] [] Required := by
  refine priced 10003 [(93,p 0x10a0c5a13549325a0e2d062a49483c718838c2),(185,p 0x10a0c59b31492e5a0e29062641482c518828c2),(92,p 0x109cc5992d492a4a0e25061e39482c518828c2),(1019,p 0xe9ac5972d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step63894 : Forces 17 181 14 [1,3,0,12,0,11,6,0,9,0,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step80093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80094⟩, True.intro⟩, step80095⟩, True.intro⟩, True.intro⟩, step80096⟩, True.intro⟩, step80097⟩, True.intro⟩, step80098⟩, step80099⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41931 : Forces 17 181 13 [1,3,0,12,0,11,6,0,9,0,10,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step63894
  decide +kernel

theorem step41932 : Forces 17 181 13 [1,3,0,0,12,11,6,0,9,0,10,0,0,8,5,2] [] Required := by
  refine priced 10003 [(93,p 0x430a0c5a1394932620e2d061482913c718838c2),(555,p 0x430a0c59b31492e5a0e290612828f3c618830c2),(93,p 0x10b663165cb524992838b1c318818c2),(92,p 0x10b263165cb524990838b1c318818c2),(186,p 0xdb263165ca52489083891c318818c2),(92,p 0x366318294a1084091c318818c2)] ?_
  decide +kernel

theorem step41933 : Forces 17 181 13 [1,3,0,0,0,11,6,12,9,0,10,0,0,8,5,2] [] Required := by
  refine priced 33 [(2,p 0x430a0c59b314918a40b51c528c4cf34618830c2),(1,p 0x10b6631664b52452903cb24418820c2),(1,p 0x6cc63052942c91c318818c2)] ?_
  decide +kernel

theorem step41934 : Forces 17 181 13 [1,3,0,0,0,11,6,0,9,12,10,0,0,8,5,2] [] Required := by
  refine priced 51 [(1,p 0x430a0c590628731264c41c5a0c5533c718838c2),(1,p 0x430a0c5906286b1264b41c5a0c4d13c718838c2),(3,p 0x216cc62c63144c941c420c3cb24418820c2),(1,p 0x6cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step80100 : Forces 17 181 15 [1,3,0,0,0,11,6,0,9,0,10,12,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41c520c4cf34618830c2),(4,p 0x42835841ab3662925cb41c520c44f34618830c2),(12,p 0x42835839ab3662925ca41c4a0c44f34518828c2),(8,p 0x2135ac325a9254941c420c3cb24418820c2),(4,p 0x1ad697294922420e3491c318818c2),(2,p 0x1ad68a52842102c91c318818c2)] ?_
  decide +kernel

theorem step80101 : Forces 17 181 15 [1,3,14,0,0,11,6,0,9,0,10,12,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step126594 : Forces 17 181 17 [1,3,0,14,0,11,6,0,9,0,10,12,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step126595 : Forces 17 181 17 [1,3,16,14,0,11,6,0,9,0,10,12,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a508420294a)] ?_
  decide +kernel

theorem step126596 : Forces 17 181 17 [1,3,0,14,16,11,6,0,9,0,10,12,0,8,5,2] [] Required := by
  refine priced 15 [(1,p 0x10a0d6106ace9aa4992d0714830941442083c718838c2)] ?_
  decide +kernel

theorem step126597 : Forces 17 181 17 [1,3,0,14,0,11,6,16,9,0,10,12,0,8,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step126598 : Forces 17 181 17 [1,3,0,14,0,11,6,0,9,16,10,12,0,8,5,2] [] Required := by
  refine priced 9997 [(526,p 0x10a0d6106ac835439a932620e2d062641483c718838c2),(527,p 0x6b5a44841c294a1c318818c2),(526,p 0x18c6)] ?_
  decide +kernel

theorem step126599 : Forces 17 181 17 [1,3,0,14,0,11,6,0,9,0,10,12,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step100449 : Forces 17 181 16 [1,3,0,14,0,11,6,0,9,0,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step126594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126595⟩, True.intro⟩, step126596⟩, True.intro⟩, True.intro⟩, step126597⟩, True.intro⟩, step126598⟩, True.intro⟩, True.intro⟩, step126599⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80102 : Forces 17 181 15 [1,3,0,14,0,11,6,0,9,0,10,12,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step100449
  decide +kernel

theorem step80103 : Forces 17 181 15 [1,3,0,0,14,11,6,0,9,0,10,12,0,8,5,2] [] Required := by
  refine priced 9999 [(163,p 0x2141ac20d5a1354932620e2d061482933c718838c2),(162,p 0x2141ac20d59d3549325a0e29061282913c718838c2),(163,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(162,p 0x2141ac20d59b31492e520e250610828f2c518828c2),(570,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step80104 : Forces 17 181 15 [1,3,0,0,0,11,6,14,9,0,10,12,0,8,5,2] [] Required := by
  refine priced 9999 [(586,p 0x2141ac20d59b314918a40b51c528c4cf34618830c2),(73,p 0x10a0d6106acc98a48b520528e44f24418820c2),(220,p 0x426b5864b52452903cb24418820c2),(403,p 0xd6b452942c91c318818c2)] ?_
  decide +kernel

theorem step80105 : Forces 17 181 15 [1,3,0,0,0,11,6,0,9,14,10,12,0,8,5,2] [] Required := by
  refine priced 10001 [(370,p 0x2141ac20d5906a8835264c41c5a0c4d13c718838c2),(124,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(617,p 0x35ad22420e3491c318818c2),(370,p 0x35ad22420e2c91c318818c2),(1112,p 0x2108)] ?_
  decide +kernel

theorem step80106 : Forces 17 181 15 [1,3,0,0,0,11,6,0,9,0,10,12,14,8,5,2] [] Required := by
  refine collision 10 12 12 14 22 ?_
  decide +kernel

theorem step63895 : Forces 17 181 14 [1,3,0,0,0,11,6,0,9,0,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step80100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80101⟩, step80102⟩, step80103⟩, True.intro⟩, True.intro⟩, step80104⟩, True.intro⟩, step80105⟩, True.intro⟩, True.intro⟩, step80106⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41935 : Forces 17 181 13 [1,3,0,0,0,11,6,0,9,0,10,12,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step63895
  decide +kernel

theorem step41936 : Forces 17 181 13 [1,3,0,0,0,11,6,0,9,0,10,0,12,8,5,2] [] Required := by
  refine priced 10001 [(513,p 0x21418b3662925cb41c520c44f34618830c2),(128,p 0x21398b325a9254a41c4a0c3cf24418820c2),(256,p 0x1d318b2e5a924c941c4a0c3cd24418820c2),(129,p 0xd98c5972d49264a0e3cb1c318818c2),(384,p 0xc98c597294922420e3491c318818c2),(257,p 0xa5282108)] ?_
  decide +kernel

theorem step21827 : Forces 17 181 12 [1,3,0,0,0,11,6,0,9,0,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step41929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41930⟩, step41931⟩, step41932⟩, True.intro⟩, True.intro⟩, step41933⟩, True.intro⟩, step41934⟩, True.intro⟩, step41935⟩, step41936⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21828 : Forces 17 181 12 [1,3,0,0,0,0,6,11,9,0,10,0,0,8,5,2] [] Required := by
  refine priced 10001 [(721,p 0x861398b3262922d4816a3934cf2c518828c2),(360,p 0x42d98c5992d4914a4113cb24418820c2),(180,p 0x2164c62cb94a48f34b24418820c2),(90,p 0x1b318c14a50d2c91c318818c2)] ?_
  decide +kernel

theorem step41937 : Forces 17 181 13 [1,3,0,0,0,0,6,0,9,11,10,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c9683954cf34618830c2),(4,p 0x861418b1ac50c624b96839544f34618830c2),(12,p 0x861398b1ac50c624b94839344f34518828c2),(8,p 0x42d98c58c628a9283913cb24418820c2),(4,p 0x1b64c62c890838f3491c318818c2),(2,p 0x1b318c10840d2c91c318818c2)] ?_
  decide +kernel

theorem step41938 : Forces 17 181 13 [1,3,12,0,0,0,6,0,9,11,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step41939 : Forces 17 181 13 [1,3,0,12,0,0,6,0,9,11,10,0,0,8,5,2] [] Required := by
  refine priced 10003 [(247,p 0x430a0c590628731264c41cbaa49483c718838c2),(309,p 0x4309ac58c62863125ca41c99e39482c518828c2),(246,p 0x216cc62c631454941c79e294824418820c2),(309,p 0x216cc62c63144c941c79e294824418820c2),(62,p 0x631821081e294a1c318818c2)] ?_
  decide +kernel

theorem step80107 : Forces 17 181 15 [1,3,0,0,12,0,6,0,9,11,10,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step80108 : Forces 17 181 15 [1,3,14,0,12,0,6,0,9,11,10,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step126600 : Forces 17 181 17 [1,3,0,14,12,0,6,0,9,11,10,0,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step126601 : Forces 17 181 17 [1,3,16,14,12,0,6,0,9,11,10,0,0,8,5,2] [] Required := by
  refine collision 2 4 8 11 30 ?_
  decide +kernel

theorem step126602 : Forces 17 181 17 [1,3,0,14,12,16,6,0,9,11,10,0,0,8,5,2] [] Required := by
  refine priced 9996 [(370,p 0x10c28316418a1cc499310716830a4144a083c718838c2),(371,p 0x10b66316318a264a0e24418820c2),(370,p 0x10b26316318a264a0e24418820c2)] ?_
  decide +kernel

theorem step126603 : Forces 17 181 17 [1,3,0,14,12,0,6,16,9,11,10,0,0,8,5,2] [] Required := by
  refine priced 10003 [(135,p 0x10c28316418a1ac48c620630e5c931441883c718838c2),(62,p 0x10c283163d8a1ac48c620630e54931439883c718838c2),(37,p 0x430a0c58d62863124c931439883c518828c2),(160,p 0x4309ec58d62863124c8314398834518828c2),(258,p 0x4309ac58c62863124c831439882c518828c2),(61,p 0x10b66b16318a22398a2c418820c2),(62,p 0x10b66316318a22398a2c418820c2),(172,p 0x10b66316318a22398a24418820c2),(62,p 0x85b318b1e398a24418820c2),(24,p 0x1b64c62c398c1c318818c2),(123,p 0x6cc630398c1c318818c2),(13,p 0x18c6)] ?_
  decide +kernel

theorem step126604 : Forces 17 181 17 [1,3,0,14,12,0,6,0,9,11,10,16,0,8,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step126605 : Forces 17 181 17 [1,3,0,14,12,0,6,0,9,11,10,0,16,8,5,2] [] Required := by
  refine priced 10001 [(230,p 0x85062c83143989325a0e5ca31441883c718838c2),(345,p 0x84e62c6b1431892e5a0e4c831439882c518828c2),(574,p 0xd98c59325071e398a24418820c2)] ?_
  decide +kernel

theorem step100450 : Forces 17 181 16 [1,3,0,14,12,0,6,0,9,11,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step126600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126601⟩, True.intro⟩, True.intro⟩, step126602⟩, True.intro⟩, step126603⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126604⟩, step126605⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80109 : Forces 17 181 15 [1,3,0,14,12,0,6,0,9,11,10,0,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step100450
  decide +kernel

theorem step80110 : Forces 17 181 15 [1,3,0,0,12,14,6,0,9,11,10,0,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step80111 : Forces 17 181 15 [1,3,0,0,12,0,6,14,9,11,10,0,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step80112 : Forces 17 181 15 [1,3,0,0,12,0,6,0,9,11,10,14,0,8,5,2] [] Required := by
  refine priced 9996 [(256,p 0x2141ac20d5906a8735264c41cb9462913c718838c2),(129,p 0x10a0d60e6ac6b545cb41c990628f2c518828c2),(384,p 0x8506b073565ca41c98e628f2c518828c2),(128,p 0x6b5a21080e63091c318818c2),(385,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step80113 : Forces 17 181 15 [1,3,0,0,12,0,6,0,9,11,10,0,14,8,5,2] [] Required := by
  refine priced 10003 [(435,p 0x10a0c58e62863125cb41c990628f2c518828c2),(507,p 0x3663164c941c78e628b24418820c2),(145,p 0x3663164c941c78e628b1c318818c2),(217,p 0x3663164c841c78e628b1c318818c2),(653,p 0x3263164c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step63896 : Forces 17 181 14 [1,3,0,0,12,0,6,0,9,11,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step80107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80108⟩, step80109⟩, True.intro⟩, step80110⟩, True.intro⟩, step80111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80112⟩, step80113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41940 : Forces 17 181 13 [1,3,0,0,12,0,6,0,9,11,10,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step63896
  decide +kernel

theorem step41941 : Forces 17 181 13 [1,3,0,0,0,12,6,0,9,11,10,0,0,8,5,2] [] Required := by
  refine priced 51 [(1,p 0x430a0c590628731264c41c5a0c5533c718838c2),(1,p 0x430a0c5906286b1264b41c5a0c4d13c718838c2),(3,p 0x216cc62c63144c941c420c3cb24418820c2),(1,p 0x6cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step41942 : Forces 17 181 13 [1,3,0,0,0,0,6,12,9,11,10,0,0,8,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step41943 : Forces 17 181 13 [1,3,0,0,0,0,6,0,9,11,10,12,0,8,5,2] [] Required := by
  refine priced 10001 [(235,p 0x42835841ab20d50e6a4c9883975513c718838c2),(118,p 0x2141ac1ed58d6a8b96839544f34518828c2),(353,p 0x10a0d60d6acb9483933cf2c518828c2),(118,p 0x84e6b0a9283913cd24418820c2),(470,p 0x35ad10840d2c91c318818c2)] ?_
  decide +kernel

theorem step41944 : Forces 17 181 13 [1,3,0,0,0,0,6,0,9,11,10,0,12,8,5,2] [] Required := by
  refine collision 8 10 12 14 20 ?_
  decide +kernel

theorem step21829 : Forces 17 181 12 [1,3,0,0,0,0,6,0,9,11,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step41937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41938⟩, step41939⟩, step41940⟩, step41941⟩, True.intro⟩, step41942⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41943⟩, step41944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41945 : Forces 17 181 13 [1,3,0,0,0,0,6,0,9,0,10,11,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c9683954cf34618830c2),(4,p 0x8506b083566cc524b96839544f34618830c2),(12,p 0x8506b073566cc524b94839344f34518828c2),(8,p 0x426b5864b524a9283913cb24418820c2),(4,p 0x6b5a5ca524890838f3491c318818c2),(2,p 0x6b5a294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step41946 : Forces 17 181 13 [1,3,12,0,0,0,6,0,9,0,10,11,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step41947 : Forces 17 181 13 [1,3,0,12,0,0,6,0,9,0,10,11,0,8,5,2] [] Required := by
  refine priced 10000 [(180,p 0x42835841ab3a6a9264c41cba641483c718838c2),(721,p 0x42835839ab3262925ca41c99e39482c518828c2),(90,p 0xd6b4b94a49321071e294a1c318818c2),(180,p 0x529421081e294a1c318818c2),(270,p 0x318c)] ?_
  decide +kernel

theorem step80114 : Forces 17 181 15 [1,3,0,0,12,0,6,0,9,0,10,11,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41ca92628f34618830c2),(4,p 0x42835841ab3662925cb41ca90628f34618830c2),(12,p 0x42835839ab3662925ca41c990628f34518828c2),(8,p 0x2135ac325a9254941c88e628b24418820c2),(4,p 0x35ad2e529244841c78c62891c318818c2),(2,p 0xd6b4529421080c63091c318818c2)] ?_
  decide +kernel

theorem step80115 : Forces 17 181 15 [1,3,14,0,12,0,6,0,9,0,10,11,0,8,5,2] [] Required := by
  refine priced 11 [(1,p 0x2141ac1ed59931492e520e4c831478a41852082902),(1,p 0x294a1084063182108),(1,p 0xa528318c)] ?_
  decide +kernel

theorem step80116 : Forces 17 181 15 [1,3,0,14,12,0,6,0,9,0,10,11,0,8,5,2] [] Required := by
  refine priced 10004 [(205,p 0x2141ac20d59d354932620e54931441883c718838c2),(41,p 0x2141ac20d59b314932620e54931441883c718838c2),(492,p 0x2141ac1cd59931492e520e4c831439882c518828c2),(164,p 0x2141ac1ad59931492a520e44731439882c518828c2),(409,p 0xa52818c6)] ?_
  decide +kernel

theorem step80117 : Forces 17 181 15 [1,3,0,0,12,14,6,0,9,0,10,11,0,8,5,2] [] Required := by
  refine priced 9999 [(129,p 0x2141ac20d5a1394932620e2d061482933c718838c2),(258,p 0x2141ac20d59d354932620e29061282913c718838c2),(129,p 0x2141ac20d59b31492e5a0e250612828f34518828c2),(129,p 0x2141ac20d59931492e520e250610828f2c518828c2),(581,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step80118 : Forces 17 181 15 [1,3,0,0,12,0,6,14,9,0,10,11,0,8,5,2] [] Required := by
  refine priced 10002 [(83,p 0x2141ac20d59b314918a40c51ca9262913c618830c2),(330,p 0x2141ac20d599314916a40b51c992628f2c518828c2),(166,p 0x2141ac1ad599314916a40b51c990628f2c518828c2),(330,p 0x2141ac1ad599314916a40a51c990628f2c518828c2),(207,p 0x6b5a5ca52478c62891c318818c2),(289,p 0x6b5a294a0c63091c318818c2)] ?_
  decide +kernel

theorem step80119 : Forces 17 181 15 [1,3,0,0,12,0,6,0,9,14,10,11,0,8,5,2] [] Required := by
  refine priced 9996 [(123,p 0x2141ac20d5906a87b5264c41cb9262913c718838c2),(741,p 0x8506b073565ca41c990628f2c518828c2),(247,p 0x6b5a21080e63091c318818c2),(247,p 0x21080e63091c318818c2)] ?_
  decide +kernel

theorem step80120 : Forces 17 181 15 [1,3,0,0,12,0,6,0,9,0,10,11,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x36629264b41ca92628f34618830c2),(4,p 0x3662925cb41ca90628f34618830c2),(12,p 0x3662925ca41c990628f34518828c2),(8,p 0x325a9254941c88e628b24418820c2),(4,p 0x2e529244841c78c62891c318818c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step63897 : Forces 17 181 14 [1,3,0,0,12,0,6,0,9,0,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step80114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80115⟩, step80116⟩, True.intro⟩, step80117⟩, True.intro⟩, step80118⟩, True.intro⟩, step80119⟩, True.intro⟩, True.intro⟩, step80120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41948 : Forces 17 181 13 [1,3,0,0,12,0,6,0,9,0,10,11,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step63897
  decide +kernel

theorem step80121 : Forces 17 181 15 [1,3,0,0,0,12,6,0,9,0,10,11,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41c520c4cf34618830c2),(4,p 0x42835841ab3662925cb41c520c44f34618830c2),(12,p 0x42835839ab3662925ca41c4a0c44f34518828c2),(8,p 0x2135ac325a9254941c420c3cb24418820c2),(4,p 0x1ad697294922420e3491c318818c2),(2,p 0x1ad68a52842102c91c318818c2)] ?_
  decide +kernel

theorem step80122 : Forces 17 181 15 [1,3,14,0,0,12,6,0,9,0,10,11,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step126606 : Forces 17 181 17 [1,3,0,14,0,12,6,0,9,0,10,11,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step126607 : Forces 17 181 17 [1,3,16,14,0,12,6,0,9,0,10,11,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a508420294a)] ?_
  decide +kernel

theorem step126608 : Forces 17 181 17 [1,3,0,14,16,12,6,0,9,0,10,11,0,8,5,2] [] Required := by
  refine priced 15 [(1,p 0x10a0d6106ace9aa4992d0714830941442083c718838c2)] ?_
  decide +kernel

theorem step126609 : Forces 17 181 17 [1,3,0,14,0,12,6,16,9,0,10,11,0,8,5,2] [] Required := by
  refine priced 10001 [(333,p 0x10a0d6106ad09aa48c520628e2d462641483c718838c2),(334,p 0x8506b07b5664c5245a9029472239482c518828c2),(666,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step126610 : Forces 17 181 17 [1,3,0,14,0,12,6,0,9,16,10,11,0,8,5,2] [] Required := by
  refine priced 9997 [(526,p 0x10a0d6106ac835439a932620e2d062641483c718838c2),(527,p 0x6b5a44841c294a1c318818c2),(526,p 0x18c6)] ?_
  decide +kernel

theorem step126611 : Forces 17 181 17 [1,3,0,14,0,12,6,0,9,0,10,11,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step100451 : Forces 17 181 16 [1,3,0,14,0,12,6,0,9,0,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step126606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126607⟩, True.intro⟩, step126608⟩, True.intro⟩, True.intro⟩, step126609⟩, True.intro⟩, step126610⟩, True.intro⟩, True.intro⟩, step126611⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80123 : Forces 17 181 15 [1,3,0,14,0,12,6,0,9,0,10,11,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step100451
  decide +kernel

theorem step80124 : Forces 17 181 15 [1,3,0,0,14,12,6,0,9,0,10,11,0,8,5,2] [] Required := by
  refine priced 9999 [(129,p 0x2141ac20d5a1394932620e2d061482933c718838c2),(258,p 0x2141ac20d59d354932620e29061282913c718838c2),(129,p 0x2141ac20d59b31492e5a0e250612828f34518828c2),(129,p 0x2141ac20d59931492e520e250610828f2c518828c2),(581,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step80125 : Forces 17 181 15 [1,3,0,0,0,12,6,14,9,0,10,11,0,8,5,2] [] Required := by
  refine priced 9999 [(586,p 0x2141ac20d59b314918a40b51c528c4cf34618830c2),(73,p 0x10a0d6106acc98a48b520528e44f24418820c2),(220,p 0x426b5864b52452903cb24418820c2),(403,p 0xd6b452942c91c318818c2)] ?_
  decide +kernel

theorem step80126 : Forces 17 181 15 [1,3,0,0,0,12,6,0,9,14,10,11,0,8,5,2] [] Required := by
  refine priced 10001 [(370,p 0x2141ac20d5906a8835264c41c5a0c4d13c718838c2),(124,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(617,p 0x35ad22420e3491c318818c2),(370,p 0x35ad22420e2c91c318818c2),(1112,p 0x2108)] ?_
  decide +kernel

theorem step80127 : Forces 17 181 15 [1,3,0,0,0,12,6,0,9,0,10,11,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x36629264b41c520c4cf34618830c2),(4,p 0x3662925cb41c520c44f34618830c2),(12,p 0x3662925ca41c4a0c44f34518828c2),(8,p 0x325a9254941c420c3cb24418820c2),(4,p 0x17294922420e3491c318818c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step63898 : Forces 17 181 14 [1,3,0,0,0,12,6,0,9,0,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step80121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80122⟩, step80123⟩, step80124⟩, True.intro⟩, True.intro⟩, step80125⟩, True.intro⟩, step80126⟩, True.intro⟩, True.intro⟩, step80127⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41949 : Forces 17 181 13 [1,3,0,0,0,12,6,0,9,0,10,11,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step63898
  decide +kernel

theorem step41950 : Forces 17 181 13 [1,3,0,0,0,0,6,12,9,0,10,11,0,8,5,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step41951 : Forces 17 181 13 [1,3,0,0,0,0,6,0,9,12,10,11,0,8,5,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step41952 : Forces 17 181 13 [1,3,0,0,0,0,6,0,9,0,10,11,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x6cc524c9683954cf34618830c2),(4,p 0x6cc524b96839544f34618830c2),(12,p 0x6cc524b94839344f34518828c2),(8,p 0x64b524a9283913cb24418820c2),(4,p 0x5ca524890838f3491c318818c2),(2,p 0x294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step21830 : Forces 17 181 12 [1,3,0,0,0,0,6,0,9,0,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step41945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41946⟩, step41947⟩, step41948⟩, step41949⟩, True.intro⟩, step41950⟩, True.intro⟩, step41951⟩, True.intro⟩, True.intro⟩, step41952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21831 : Forces 17 181 12 [1,3,0,0,0,0,6,0,9,0,10,0,11,8,5,2] [] Required := by
  refine priced 10000 [(222,p 0x4283166cc524b94839344f2c518828c2),(445,p 0x3e6b1664b524a9283913cb24418820c2),(222,p 0x3e6b165cb52499283913cb24418820c2),(444,p 0x3663165cb52499283913cb24418820c2),(445,p 0x3663165cb524992838f3cb1c318818c2),(666,p 0xa5286962108)] ?_
  decide +kernel

end Pure17L181
