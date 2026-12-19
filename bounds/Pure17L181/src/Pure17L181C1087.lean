import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step53522 : Forces 17 181 13 [1,3,0,0,9,0,10,0,0,0,8,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c283166d964b41ca92628f34618830c2),(4,p 0x10c283166d95cb41ca90628f34618830c2),(12,p 0x10c273166d95ca41c990628f34518828c2),(8,p 0x10b6631665754941c88e628b24418820c2),(4,p 0xdb263165d544841c78c62891c318818c2),(2,p 0x36631855321080c63091c318818c2)] ?_
  decide +kernel

theorem step53523 : Forces 17 181 13 [1,3,12,0,9,0,10,0,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c2a99084063182108)] ?_
  decide +kernel

theorem step53524 : Forces 17 181 13 [1,3,0,12,9,0,10,0,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 9998 [(88,p 0x861418b3ecb25a0e54931441883c718838c2),(531,p 0x861418b36cae5a0e4c8314398834618830c2),(89,p 0x861398b32cae520e4c8314398834518828c2),(88,p 0x85b318b32baa4a0e44731431882c518828c2),(89,p 0x85b318b32baa4a0e44731431882c418820c2),(88,p 0x18c6154c8420318c),(797,p 0xaa64210),(88,p 0x2a4a52)] ?_
  decide +kernel

theorem step53525 : Forces 17 181 13 [1,3,0,0,9,12,10,0,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 10006 [(131,p 0x861418b3acae5a0e29061282913c718838c2),(392,p 0x861418b3acae5a0e290612828f34618830c2),(131,p 0x861418b36cae5a0e290612828f34618830c2),(392,p 0x1d64c62cbaa990838b1c318818c2),(196,p 0x1b318c2e99084091c318818c2),(65,p 0x2a4a52),(66,p 0x4a52)] ?_
  decide +kernel

theorem step90210 : Forces 17 181 15 [1,3,0,0,9,0,10,12,0,0,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36c98940b49ca92628f34618830c2),(4,p 0x861418b36c96940b49ca90628f34618830c2),(12,p 0x861398b36c96940a49c990628f34518828c2),(8,p 0x85b318b32b94940949c88e628b24418820c2),(4,p 0xdb263165ca4a478c62891c318818c2),(2,p 0xd98c61525290c63091c318818c2)] ?_
  decide +kernel

theorem step90211 : Forces 17 181 15 [1,3,14,0,9,0,10,12,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc630a9294863182108)] ?_
  decide +kernel

theorem step90212 : Forces 17 181 15 [1,3,0,14,9,0,10,12,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x4309cc59964b4a0524e4c8314398834518828c2)] ?_
  decide +kernel

theorem step90213 : Forces 17 181 15 [1,3,0,0,9,14,10,12,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x430a0c59d64b4a05a4e29261292913c618830c2),(1,p 0x759318b2e99294091c318818c2),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step90214 : Forces 17 181 15 [1,3,0,0,9,0,10,12,14,0,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x4309cc599314916a40a51c990628f2c518828c2),(834,p 0xeb263165ca52478c628b1c318818c2)] ?_
  decide +kernel

theorem step90215 : Forces 17 181 15 [1,3,0,0,9,0,10,12,0,14,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step90216 : Forces 17 181 15 [1,3,0,0,9,0,10,12,0,0,8,14,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step90217 : Forces 17 181 15 [1,3,0,0,9,0,10,12,0,0,8,0,14,6,5,2] [] Required := by
  refine priced 9999 [(952,p 0x21398b32b96940a49c990628f2c518828c2),(477,p 0x3263165ca4a478c62891c318818c2)] ?_
  decide +kernel

theorem step71655 : Forces 17 181 14 [1,3,0,0,9,0,10,12,0,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90211⟩, step90212⟩, True.intro⟩, step90213⟩, True.intro⟩, True.intro⟩, step90214⟩, step90215⟩, True.intro⟩, step90216⟩, step90217⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53526 : Forces 17 181 13 [1,3,0,0,9,0,10,12,0,0,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71655
  decide +kernel

theorem step90218 : Forces 17 181 15 [1,3,0,0,9,0,10,0,12,0,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41ca92628f34618830c2),(4,p 0x861418b3662925cb41ca90628f34618830c2),(12,p 0x861398b3662925ca41c990628f34518828c2),(8,p 0x85b318b325a9254941c88e628b24418820c2),(4,p 0x6d9318b2e529244841c78c62891c318818c2),(2,p 0x6cc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step90219 : Forces 17 181 15 [1,3,14,0,9,0,10,0,12,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x366318294a1084063182108)] ?_
  decide +kernel

theorem step90220 : Forces 17 181 15 [1,3,0,14,9,0,10,0,12,0,8,0,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x4309cc59931492e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step90221 : Forces 17 181 15 [1,3,0,0,9,14,10,0,12,0,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x430a0c59b31492e5a0e250612828f34618830c2),(666,p 0xeb263165ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step90222 : Forces 17 181 15 [1,3,0,0,9,0,10,14,12,0,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x4309cc599314916a40a51c990628f2c518828c2),(834,p 0xeb263165ca52478c628b1c318818c2)] ?_
  decide +kernel

theorem step113343 : Forces 17 181 16 [1,3,0,0,9,0,10,0,12,14,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step113344 : Forces 17 181 16 [1,3,15,0,9,0,10,0,12,14,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step143627 : Forces 17 181 17 [1,3,0,15,9,0,10,0,12,14,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step143628 : Forces 17 181 17 [1,3,16,15,9,0,10,0,12,14,8,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 34 ?_
  decide +kernel

theorem step143629 : Forces 17 181 17 [1,3,0,15,9,16,10,0,12,14,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 26 ?_
  decide +kernel

theorem step143630 : Forces 17 181 17 [1,3,0,15,9,0,10,16,12,14,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step143631 : Forces 17 181 17 [1,3,0,15,9,0,10,0,12,14,8,16,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 24 ?_
  decide +kernel

theorem step143632 : Forces 17 181 17 [1,3,0,15,9,0,10,0,12,14,8,0,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step113345 : Forces 17 181 16 [1,3,0,15,9,0,10,0,12,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step143627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143628⟩, True.intro⟩, True.intro⟩, step143629⟩, True.intro⟩, step143630⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143631⟩, step143632⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113346 : Forces 17 181 16 [1,3,0,0,9,15,10,0,12,14,8,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 34 ?_
  decide +kernel

theorem step113347 : Forces 17 181 16 [1,3,0,0,9,0,10,15,12,14,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x861398b18c50c624990628f2c518828c2),(834,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step143633 : Forces 17 181 17 [1,3,0,0,9,0,10,0,12,14,8,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step143634 : Forces 17 181 17 [1,3,16,0,9,0,10,0,12,14,8,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step166459 : Forces 17 181 18 [1,3,0,16,9,0,10,0,12,14,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e549314398834618830c2),(4,p 0x8506b0835635aa2e5a0e548314398834618830c2),(12,p 0x8506b0735635aa2e520e4c8314398834518828c2),(8,p 0x109ad615250722398a24418820c2),(4,p 0x1ad69121071e318a1c318818c2),(2,p 0x1ad688420318c1c318818c2)] ?_
  decide +kernel

theorem step166460 : Forces 17 181 18 [1,3,17,16,9,0,10,0,12,14,8,15,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 37 ?_
  decide +kernel

theorem step166461 : Forces 17 181 18 [1,3,0,16,9,17,10,0,12,14,8,15,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step166462 : Forces 17 181 18 [1,3,0,16,9,0,10,17,12,14,8,15,0,6,5,2] [] Required := by
  refine priced 9998 [(769,p 0x10a0d6106ac6b544c8314398834518828c2),(2308,p 0x631818c6)] ?_
  decide +kernel

theorem step166463 : Forces 17 181 18 [1,3,0,16,9,0,10,0,12,14,8,15,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step143635 : Forces 17 181 17 [1,3,0,16,9,0,10,0,12,14,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step166459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166460⟩, True.intro⟩, True.intro⟩, step166461⟩, True.intro⟩, step166462⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143636 : Forces 17 181 17 [1,3,0,0,9,16,10,0,12,14,8,15,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 26 ?_
  decide +kernel

theorem step143637 : Forces 17 181 17 [1,3,0,0,9,0,10,16,12,14,8,15,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step143638 : Forces 17 181 17 [1,3,0,0,9,0,10,0,12,14,8,15,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step113348 : Forces 17 181 16 [1,3,0,0,9,0,10,0,12,14,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step143633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143634⟩, step143635⟩, True.intro⟩, step143636⟩, True.intro⟩, step143637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113349 : Forces 17 181 16 [1,3,0,0,9,0,10,0,12,14,8,0,15,6,5,2] [] Required := by
  refine collision 8 10 12 15 26 ?_
  decide +kernel

theorem step90223 : Forces 17 181 15 [1,3,0,0,9,0,10,0,12,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113344⟩, step113345⟩, True.intro⟩, step113346⟩, True.intro⟩, step113347⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113348⟩, step113349⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113350 : Forces 17 181 16 [1,3,0,0,9,0,10,0,12,0,8,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41ca92628f34618830c2),(4,p 0x42835841ab3662925cb41ca90628f34618830c2),(12,p 0x42835839ab3662925ca41c990628f34518828c2),(8,p 0x2135ac325a9254941c88e628b24418820c2),(4,p 0x35ad2e529244841c78c62891c318818c2),(2,p 0xd6b4529421080c63091c318818c2)] ?_
  decide +kernel

theorem step113351 : Forces 17 181 16 [1,3,15,0,9,0,10,0,12,0,8,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a294a1084063182108)] ?_
  decide +kernel

theorem step113352 : Forces 17 181 16 [1,3,0,15,9,0,10,0,12,0,8,14,0,6,5,2] [] Required := by
  refine priced 10003 [(541,p 0x2141ac20d59b3149325a0e4c9314398834618830c2),(270,p 0x2141ac1ed59931492e520e4c8314398834518828c2),(270,p 0x14a508420318c1c318818c2)] ?_
  decide +kernel

theorem step113353 : Forces 17 181 16 [1,3,0,0,9,15,10,0,12,0,8,14,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac20d59b31492e5a0e250612828f34618830c2),(1,p 0x14a50842018c6)] ?_
  decide +kernel

theorem step113354 : Forces 17 181 16 [1,3,0,0,9,0,10,15,12,0,8,14,0,6,5,2] [] Required := by
  refine priced 9999 [(533,p 0x2141ac20d59b314918a40b51c992628f34618830c2),(267,p 0x2141ac1ed599314916a40a51c990628f2c518828c2),(133,p 0x6b5a5ca52478c62891c318818c2),(267,p 0x294a0c63091c318818c2)] ?_
  decide +kernel

theorem step143639 : Forces 17 181 17 [1,3,0,0,9,0,10,0,12,15,8,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step143640 : Forces 17 181 17 [1,3,16,0,9,0,10,0,12,15,8,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step143641 : Forces 17 181 17 [1,3,0,16,9,0,10,0,12,15,8,14,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x8506b0835635aa2e5a0e4c8314398834618830c2),(1,p 0x10840631818c6)] ?_
  decide +kernel

theorem step143642 : Forces 17 181 17 [1,3,0,0,9,16,10,0,12,15,8,14,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 35 ?_
  decide +kernel

theorem step143643 : Forces 17 181 17 [1,3,0,0,9,0,10,16,12,15,8,14,0,6,5,2] [] Required := by
  refine priced 9999 [(714,p 0x2141ac20d58d6a8990628f2c518828c2),(715,p 0xd6b478c628b1c318818c2),(1428,p 0x18c61218c6)] ?_
  decide +kernel

theorem step143644 : Forces 17 181 17 [1,3,0,0,9,0,10,0,12,15,8,14,16,6,5,2] [] Required := by
  refine collision 8 10 12 15 27 ?_
  decide +kernel

theorem step113355 : Forces 17 181 16 [1,3,0,0,9,0,10,0,12,15,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step143639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143640⟩, step143641⟩, True.intro⟩, step143642⟩, True.intro⟩, step143643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113356 : Forces 17 181 16 [1,3,0,0,9,0,10,0,12,0,8,14,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x36629264b41ca92628f34618830c2),(4,p 0x3662925cb41ca90628f34618830c2),(12,p 0x3662925ca41c990628f34518828c2),(8,p 0x325a9254941c88e628b24418820c2),(4,p 0x2e529244841c78c62891c318818c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step90224 : Forces 17 181 15 [1,3,0,0,9,0,10,0,12,0,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step113350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113351⟩, step113352⟩, True.intro⟩, step113353⟩, True.intro⟩, step113354⟩, True.intro⟩, step113355⟩, True.intro⟩, True.intro⟩, step113356⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90225 : Forces 17 181 15 [1,3,0,0,9,0,10,0,12,0,8,0,14,6,5,2] [] Required := by
  refine priced 10001 [(69,p 0x21418b3662925cb41c992628f34618830c2),(278,p 0x21418b3262925cb41c992628f34618830c2),(70,p 0x21418b3262925ca41c990628f2c518828c2),(139,p 0x21398b325a925ca41c990628f2c518828c2),(69,p 0x21398b325a925ca41c88e628d2c518828c2),(69,p 0x1b318b2e5a924c941c78e628b24418820c2),(903,p 0x1b318b2e5a924c841c78c628b1c318818c2),(70,p 0x19318b2e5a924c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step71656 : Forces 17 181 14 [1,3,0,0,9,0,10,0,12,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90219⟩, step90220⟩, True.intro⟩, step90221⟩, True.intro⟩, step90222⟩, True.intro⟩, step90223⟩, True.intro⟩, step90224⟩, step90225⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53527 : Forces 17 181 13 [1,3,0,0,9,0,10,0,12,0,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71656
  decide +kernel

theorem step90226 : Forces 17 181 15 [1,3,0,0,9,0,10,0,0,12,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41ca92628f34618830c2),(4,p 0x861418b1ac5195cb41ca90628f34618830c2),(12,p 0x861398b1ac5195ca41c990628f34518828c2),(8,p 0x85b318b18c51754941c88e628b24418820c2),(4,p 0x36c98c59544841c78c62891c318818c2),(2,p 0xd98c61321080c63091c318818c2)] ?_
  decide +kernel

theorem step90227 : Forces 17 181 15 [1,3,14,0,9,0,10,0,0,12,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc63099084063182108)] ?_
  decide +kernel

theorem step113357 : Forces 17 181 16 [1,3,0,14,9,0,10,0,0,12,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628cb25a0e549314398834618830c2),(4,p 0x430a0c58d628cae5a0e548314398834618830c2),(12,p 0x4309cc58d628cae520e4c8314398834518828c2),(8,p 0x216cc62c63145d5250722398a24418820c2),(4,p 0xdb2631655121071e318a1c318818c2),(2,p 0x3663184c8420318c1c318818c2)] ?_
  decide +kernel

theorem step113358 : Forces 17 181 16 [1,3,15,14,9,0,10,0,0,12,8,0,0,6,5,2] [] Required := by
  refine priced 9997 [(2,p 0x2185062c831465931072e518a24c41061873083982),(46,p 0x2185062c831465931072a498a20c40e61863083182),(2,p 0x2185062c7b146592d072a498a20c40e61863083182),(78,p 0x2185062c6b146572d072a418a1cc40c61863083182),(321,p 0x861418b18c5195ca41c99062873103186),(379,p 0x42f98c58c628baa4a0e4473143188),(81,p 0x216cc62c63145d5250722398a),(308,p 0x10b263165d521071e398a),(14,p 0x3663184d121071e318a),(29,p 0x3663184c8420318c),(754,p 0x63184c8420318c),(224,p 0x18c608420318c)] ?_
  decide +kernel

theorem step113359 : Forces 17 181 16 [1,3,0,14,9,15,10,0,0,12,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(702,p 0x2185062c6b146572d07128308414420834618830c2),(175,p 0x85b318b18c51754941c420c2c518828c2),(176,p 0x318c264210)] ?_
  decide +kernel

theorem step143645 : Forces 17 181 17 [1,3,0,14,9,0,10,15,0,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step143646 : Forces 17 181 17 [1,3,16,14,9,0,10,15,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step143647 : Forces 17 181 17 [1,3,0,14,9,16,10,15,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step166464 : Forces 17 181 18 [1,3,0,14,9,0,10,15,16,12,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step166465 : Forces 17 181 18 [1,3,17,14,9,0,10,15,16,12,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step166466 : Forces 17 181 18 [1,3,0,14,9,17,10,15,16,12,8,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 36 ?_
  decide +kernel

theorem step166467 : Forces 17 181 18 [1,3,0,14,9,0,10,15,16,12,8,17,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step166468 : Forces 17 181 18 [1,3,0,14,9,0,10,15,16,12,8,0,17,6,5,2] [] Required := by
  refine collision 8 10 12 15 28 ?_
  decide +kernel

theorem step143648 : Forces 17 181 17 [1,3,0,14,9,0,10,15,16,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step166464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166465⟩, True.intro⟩, True.intro⟩, step166466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166467⟩, step166468⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143649 : Forces 17 181 17 [1,3,0,14,9,0,10,15,0,12,8,16,0,6,5,2] [] Required := by
  refine priced 9997 [(294,p 0x10a0d6106ac735464c4a05a4e4c931441883c618830c2),(588,p 0x8506b0735664b4a0524e44831439882c518828c2),(883,p 0x12948631818c6)] ?_
  decide +kernel

theorem step143650 : Forces 17 181 17 [1,3,0,14,9,0,10,15,0,12,8,0,16,6,5,2] [] Required := by
  refine priced 10002 [(303,p 0x85062c731464b4a05a4e4c8314418834618830c2),(606,p 0x84e62c63145cb4a0524e44731439882c518828c2),(152,p 0xc98c59525281e318a24418820c2),(1363,p 0x94a4318c)] ?_
  decide +kernel

theorem step113360 : Forces 17 181 16 [1,3,0,14,9,0,10,15,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step143645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143646⟩, True.intro⟩, True.intro⟩, step143647⟩, True.intro⟩, True.intro⟩, step143648⟩, True.intro⟩, True.intro⟩, step143649⟩, step143650⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143651 : Forces 17 181 17 [1,3,0,14,9,0,10,0,15,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step143652 : Forces 17 181 17 [1,3,16,14,9,0,10,0,15,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step143653 : Forces 17 181 17 [1,3,0,14,9,16,10,0,15,12,8,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 35 ?_
  decide +kernel

theorem step166469 : Forces 17 181 18 [1,3,0,14,9,0,10,16,15,12,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step166470 : Forces 17 181 18 [1,3,17,14,9,0,10,16,15,12,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step166471 : Forces 17 181 18 [1,3,0,14,9,17,10,16,15,12,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 27 ?_
  decide +kernel

theorem step175553 : Forces 17 181 19 [1,3,0,14,9,0,10,16,15,12,8,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b54549314398834618830c2),(4,p 0x10a0d6106ac6b54548314398834618830c2),(12,p 0x10a0d60e6ac6b544c8314398834518828c2),(8,p 0x2135ac22398a24418820c2),(4,p 0x35ad1e318a1c318818c2),(2,p 0xd6b4318c1c318818c2)] ?_
  decide +kernel

theorem step175554 : Forces 17 181 19 [1,3,18,14,9,0,10,16,15,12,8,17,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 35 ?_
  decide +kernel

theorem step175555 : Forces 17 181 19 [1,3,0,14,9,18,10,16,15,12,8,17,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 37 ?_
  decide +kernel

theorem step175556 : Forces 17 181 19 [1,3,0,14,9,0,10,16,15,12,8,17,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step166472 : Forces 17 181 18 [1,3,0,14,9,0,10,16,15,12,8,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step175553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175554⟩, True.intro⟩, True.intro⟩, step175555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175556⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166473 : Forces 17 181 18 [1,3,0,14,9,0,10,16,15,12,8,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 14 23 ?_
  decide +kernel

theorem step143654 : Forces 17 181 17 [1,3,0,14,9,0,10,16,15,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step166469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166470⟩, True.intro⟩, True.intro⟩, step166471⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166472⟩, step166473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143655 : Forces 17 181 17 [1,3,0,14,9,0,10,0,15,12,8,16,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x8506b0835635aa2e5a0e4c8314398834618830c2),(1,p 0x10840631818c6)] ?_
  decide +kernel

theorem step143656 : Forces 17 181 17 [1,3,0,14,9,0,10,0,15,12,8,0,16,6,5,2] [] Required := by
  refine collision 8 10 12 15 27 ?_
  decide +kernel

theorem step113361 : Forces 17 181 16 [1,3,0,14,9,0,10,0,15,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step143651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143652⟩, True.intro⟩, True.intro⟩, step143653⟩, True.intro⟩, step143654⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143655⟩, step143656⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113362 : Forces 17 181 16 [1,3,0,14,9,0,10,0,0,12,8,15,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 23 ?_
  decide +kernel

theorem step113363 : Forces 17 181 16 [1,3,0,14,9,0,10,0,0,12,8,0,15,6,5,2] [] Required := by
  refine priced 10004 [(690,p 0x10a0c58d628cae5a0e4c8314398834518828c2),(517,p 0x3263165d321071e318a24418820c2),(345,p 0x264210)] ?_
  decide +kernel

theorem step90228 : Forces 17 181 15 [1,3,0,14,9,0,10,0,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113358⟩, True.intro⟩, True.intro⟩, step113359⟩, True.intro⟩, step113360⟩, step113361⟩, True.intro⟩, True.intro⟩, step113362⟩, step113363⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90229 : Forces 17 181 15 [1,3,0,0,9,14,10,0,0,12,8,0,0,6,5,2] [] Required := by
  refine priced 10006 [(556,p 0x430a0c58e628cae5a0e290612829134618830c2),(1111,p 0x759318b2a890838b1c318818c2)] ?_
  decide +kernel

theorem step113364 : Forces 17 181 16 [1,3,0,0,9,0,10,14,0,12,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step113365 : Forces 17 181 16 [1,3,15,0,9,0,10,14,0,12,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1294863182108)] ?_
  decide +kernel

theorem step113366 : Forces 17 181 16 [1,3,0,15,9,0,10,14,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 24 ?_
  decide +kernel

theorem step113367 : Forces 17 181 16 [1,3,0,0,9,15,10,14,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 24 ?_
  decide +kernel

theorem step143657 : Forces 17 181 17 [1,3,0,0,9,0,10,14,15,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c28316358a18c48c620a92628f34618830c2),(4,p 0x861418b1ac50c624a90628f34618830c2),(12,p 0x861398b1ac50c624990628f34518828c2),(8,p 0x42d98c58c62888e628b24418820c2),(4,p 0x1b64c62c78c62891c318818c2),(2,p 0x1b318c0c63091c318818c2)] ?_
  decide +kernel

theorem step143658 : Forces 17 181 17 [1,3,16,0,9,0,10,14,15,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step166474 : Forces 17 181 18 [1,3,0,16,9,0,10,14,15,12,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step166475 : Forces 17 181 18 [1,3,17,16,9,0,10,14,15,12,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step166476 : Forces 17 181 18 [1,3,0,16,9,17,10,14,15,12,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 27 ?_
  decide +kernel

theorem step166477 : Forces 17 181 18 [1,3,0,16,9,0,10,14,15,12,8,17,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 25 ?_
  decide +kernel

theorem step166478 : Forces 17 181 18 [1,3,0,16,9,0,10,14,15,12,8,0,17,6,5,2] [] Required := by
  refine priced 10000 [(588,p 0x10a0c58d62863124c831439882c518828c2),(1177,p 0x19318b1e318a24318818c2)] ?_
  decide +kernel

theorem step143659 : Forces 17 181 17 [1,3,0,16,9,0,10,14,15,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step166474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166475⟩, True.intro⟩, True.intro⟩, step166476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166477⟩, step166478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143660 : Forces 17 181 17 [1,3,0,0,9,16,10,14,15,12,8,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 35 ?_
  decide +kernel

theorem step143661 : Forces 17 181 17 [1,3,0,0,9,0,10,14,15,12,8,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step143662 : Forces 17 181 17 [1,3,0,0,9,0,10,14,15,12,8,0,16,6,5,2] [] Required := by
  refine collision 7 9 12 16 29 ?_
  decide +kernel

theorem step113368 : Forces 17 181 16 [1,3,0,0,9,0,10,14,15,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step143657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143658⟩, step143659⟩, True.intro⟩, step143660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143661⟩, step143662⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143663 : Forces 17 181 17 [1,3,0,0,9,0,10,14,0,12,8,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49ca92628f34618830c2),(4,p 0x2141ac20d58d6a8c96940b49ca90628f34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c990628f34518828c2),(8,p 0x84d6b0b94940949c88e628b24418820c2),(4,p 0x1ad68a4a478c62891c318818c2),(2,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step143664 : Forces 17 181 17 [1,3,16,0,9,0,10,14,0,12,8,15,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step143665 : Forces 17 181 17 [1,3,0,16,9,0,10,14,0,12,8,15,0,6,5,2] [] Required := by
  refine priced 9997 [(357,p 0x10a0d6106ac735464c4a05a4e4c9314418834618830c2),(357,p 0x10a0d6106ac6b5464b4a05a4e4c8314398834518828c2),(357,p 0x1ad6894a4318c1c318818c2),(1072,p 0x12948631818c6)] ?_
  decide +kernel

theorem step143666 : Forces 17 181 17 [1,3,0,0,9,16,10,14,0,12,8,15,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step166479 : Forces 17 181 18 [1,3,0,0,9,0,10,14,16,12,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8a92628f34618830c2),(4,p 0x2141ac20d58d6a8a90628f34618830c2),(12,p 0x2141ac1cd58d6a8990628f34518828c2),(8,p 0x84d6b088e628b24418820c2),(4,p 0xd6b478c62891c318818c2),(2,p 0x35ad0c63091c318818c2)] ?_
  decide +kernel

theorem step166480 : Forces 17 181 18 [1,3,17,0,9,0,10,14,16,12,8,15,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step166481 : Forces 17 181 18 [1,3,0,17,9,0,10,14,16,12,8,15,0,6,5,2] [] Required := by
  refine priced 9998 [(769,p 0x10a0d6106ac6b544c8314398834518828c2),(2308,p 0x631818c6)] ?_
  decide +kernel

theorem step166482 : Forces 17 181 18 [1,3,0,0,9,17,10,14,16,12,8,15,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 36 ?_
  decide +kernel

theorem step166483 : Forces 17 181 18 [1,3,0,0,9,0,10,14,16,12,8,15,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step143667 : Forces 17 181 17 [1,3,0,0,9,0,10,14,16,12,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step166479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166480⟩, step166481⟩, True.intro⟩, step166482⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143668 : Forces 17 181 17 [1,3,0,0,9,0,10,14,0,12,8,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0xc98940b49ca92628f34618830c2),(4,p 0xc96940b49ca90628f34618830c2),(12,p 0xc96940a49c990628f34518828c2),(8,p 0xb94940949c88e628b24418820c2),(4,p 0xa4a478c62891c318818c2),(2,p 0x25290c63091c318818c2)] ?_
  decide +kernel

theorem step113369 : Forces 17 181 16 [1,3,0,0,9,0,10,14,0,12,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step143663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143664⟩, step143665⟩, True.intro⟩, step143666⟩, True.intro⟩, True.intro⟩, step143667⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113370 : Forces 17 181 16 [1,3,0,0,9,0,10,14,0,12,8,0,15,6,5,2] [] Required := by
  refine priced 10002 [(135,p 0x10a0c58e628c96940b49c992629134618830c2),(270,p 0x10a0c58d628c96940b49c990628f34518828c2),(271,p 0x109cc58c628b96940a49c890628f2c518828c2),(1081,p 0x3263165494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step90230 : Forces 17 181 15 [1,3,0,0,9,0,10,14,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113365⟩, step113366⟩, True.intro⟩, step113367⟩, True.intro⟩, True.intro⟩, step113368⟩, True.intro⟩, True.intro⟩, step113369⟩, step113370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113371 : Forces 17 181 16 [1,3,0,0,9,0,10,0,14,12,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step113372 : Forces 17 181 16 [1,3,15,0,9,0,10,0,14,12,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step143669 : Forces 17 181 17 [1,3,0,15,9,0,10,0,14,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step143670 : Forces 17 181 17 [1,3,16,15,9,0,10,0,14,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step143671 : Forces 17 181 17 [1,3,0,15,9,16,10,0,14,12,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 26 ?_
  decide +kernel

theorem step143672 : Forces 17 181 17 [1,3,0,15,9,0,10,16,14,12,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step143673 : Forces 17 181 17 [1,3,0,15,9,0,10,0,14,12,8,16,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 24 ?_
  decide +kernel

theorem step143674 : Forces 17 181 17 [1,3,0,15,9,0,10,0,14,12,8,0,16,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x84e62c6b1431892e520e4c8314398834518828c2),(1,p 0xc98c59121071e318a1c318818c2)] ?_
  decide +kernel

theorem step113373 : Forces 17 181 16 [1,3,0,15,9,0,10,0,14,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step143669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143670⟩, True.intro⟩, True.intro⟩, step143671⟩, True.intro⟩, step143672⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143673⟩, step143674⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113374 : Forces 17 181 16 [1,3,0,0,9,15,10,0,14,12,8,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 34 ?_
  decide +kernel

theorem step143675 : Forces 17 181 17 [1,3,0,0,9,0,10,15,14,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c28316358a18c48c620a92628f34618830c2),(4,p 0x861418b1ac50c624a90628f34618830c2),(12,p 0x861398b1ac50c624990628f34518828c2),(8,p 0x42d98c58c62888e628b24418820c2),(4,p 0x1b64c62c78c62891c318818c2),(2,p 0x1b318c0c63091c318818c2)] ?_
  decide +kernel

theorem step143676 : Forces 17 181 17 [1,3,16,0,9,0,10,15,14,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step143677 : Forces 17 181 17 [1,3,0,16,9,0,10,15,14,12,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step143678 : Forces 17 181 17 [1,3,0,0,9,16,10,15,14,12,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 26 ?_
  decide +kernel

theorem step166484 : Forces 17 181 18 [1,3,0,0,9,0,10,15,14,12,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8a92628f34618830c2),(4,p 0x2141ac20d58d6a8a90628f34618830c2),(12,p 0x2141ac1cd58d6a8990628f34518828c2),(8,p 0x84d6b088e628b24418820c2),(4,p 0xd6b478c62891c318818c2),(2,p 0x35ad0c63091c318818c2)] ?_
  decide +kernel

theorem step166485 : Forces 17 181 18 [1,3,17,0,9,0,10,15,14,12,8,16,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step166486 : Forces 17 181 18 [1,3,0,17,9,0,10,15,14,12,8,16,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 26 ?_
  decide +kernel

theorem step166487 : Forces 17 181 18 [1,3,0,0,9,17,10,15,14,12,8,16,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 36 ?_
  decide +kernel

theorem step166488 : Forces 17 181 18 [1,3,0,0,9,0,10,15,14,12,8,16,17,6,5,2] [] Required := by
  refine collision 6 9 11 14 39 ?_
  decide +kernel

theorem step143679 : Forces 17 181 17 [1,3,0,0,9,0,10,15,14,12,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step166484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166485⟩, step166486⟩, True.intro⟩, step166487⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143680 : Forces 17 181 17 [1,3,0,0,9,0,10,15,14,12,8,0,16,6,5,2] [] Required := by
  refine collision 7 9 12 16 29 ?_
  decide +kernel

theorem step113375 : Forces 17 181 16 [1,3,0,0,9,0,10,15,14,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step143675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143676⟩, step143677⟩, True.intro⟩, step143678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143679⟩, step143680⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143681 : Forces 17 181 17 [1,3,0,0,9,0,10,0,14,12,8,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step143682 : Forces 17 181 17 [1,3,16,0,9,0,10,0,14,12,8,15,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step166489 : Forces 17 181 18 [1,3,0,16,9,0,10,0,14,12,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e549314398834618830c2),(4,p 0x8506b0835635aa2e5a0e548314398834618830c2),(12,p 0x8506b0735635aa2e520e4c8314398834518828c2),(8,p 0x109ad615250722398a24418820c2),(4,p 0x1ad69121071e318a1c318818c2),(2,p 0x1ad688420318c1c318818c2)] ?_
  decide +kernel

theorem step166490 : Forces 17 181 18 [1,3,17,16,9,0,10,0,14,12,8,15,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step166491 : Forces 17 181 18 [1,3,0,16,9,17,10,0,14,12,8,15,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step166492 : Forces 17 181 18 [1,3,0,16,9,0,10,17,14,12,8,15,0,6,5,2] [] Required := by
  refine priced 9998 [(769,p 0x10a0d6106ac6b544c8314398834518828c2),(2308,p 0x631818c6)] ?_
  decide +kernel

theorem step166493 : Forces 17 181 18 [1,3,0,16,9,0,10,0,14,12,8,15,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step143683 : Forces 17 181 17 [1,3,0,16,9,0,10,0,14,12,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step166489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166490⟩, True.intro⟩, True.intro⟩, step166491⟩, True.intro⟩, step166492⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166493⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143684 : Forces 17 181 17 [1,3,0,0,9,16,10,0,14,12,8,15,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step143685 : Forces 17 181 17 [1,3,0,0,9,0,10,16,14,12,8,15,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step143686 : Forces 17 181 17 [1,3,0,0,9,0,10,0,14,12,8,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64b41ca92628f34618830c2),(4,p 0x5cb41ca90628f34618830c2),(12,p 0x5ca41c990628f34518828c2),(8,p 0x54941c88e628b24418820c2),(4,p 0x44841c78c62891c318818c2),(2,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step113376 : Forces 17 181 16 [1,3,0,0,9,0,10,0,14,12,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step143681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143682⟩, step143683⟩, True.intro⟩, step143684⟩, True.intro⟩, step143685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143686⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113377 : Forces 17 181 16 [1,3,0,0,9,0,10,0,14,12,8,0,15,6,5,2] [] Required := by
  refine collision 8 10 12 15 26 ?_
  decide +kernel

theorem step90231 : Forces 17 181 15 [1,3,0,0,9,0,10,0,14,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113372⟩, step113373⟩, True.intro⟩, step113374⟩, True.intro⟩, step113375⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113376⟩, step113377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90232 : Forces 17 181 15 [1,3,0,0,9,0,10,0,0,12,8,14,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x42835841ab1cd51964b41c992628f34618830c2),(357,p 0x1321080c63091c318818c2),(358,p 0x26421018c61218c6)] ?_
  decide +kernel

theorem step90233 : Forces 17 181 15 [1,3,0,0,9,0,10,0,0,12,8,0,14,6,5,2] [] Required := by
  refine collision 9 11 12 14 20 ?_
  decide +kernel

theorem step71657 : Forces 17 181 14 [1,3,0,0,9,0,10,0,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90227⟩, step90228⟩, True.intro⟩, step90229⟩, True.intro⟩, step90230⟩, step90231⟩, True.intro⟩, True.intro⟩, step90232⟩, step90233⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53528 : Forces 17 181 13 [1,3,0,0,9,0,10,0,0,12,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71657
  decide +kernel

theorem step53529 : Forces 17 181 13 [1,3,0,0,9,0,10,0,0,0,8,12,0,6,5,2] [] Required := by
  refine priced 9999 [(60,p 0x8506b0835675964b41ca9262913c718838c2),(654,p 0x8506b0835675964b41c992628f34618830c2),(417,p 0x55321080c63091c318818c2),(59,p 0x154c84202108),(120,p 0xaa64210),(59,p 0x2a4a52)] ?_
  decide +kernel

theorem step53530 : Forces 17 181 13 [1,3,0,0,9,0,10,0,0,0,8,0,12,6,5,2] [] Required := by
  refine priced 10001 [(455,p 0x4273166d95ca41c990628f34518828c2),(454,p 0x4273166575ca41c990628f2c518828c2),(455,p 0x3263165d544841c78c62891c318818c2)] ?_
  decide +kernel

theorem step28826 : Forces 17 181 12 [1,3,0,0,9,0,10,0,0,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step53522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53523⟩, step53524⟩, True.intro⟩, step53525⟩, True.intro⟩, step53526⟩, step53527⟩, step53528⟩, True.intro⟩, step53529⟩, step53530⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12007 : Forces 17 181 11 [1,3,0,0,9,0,10,0,0,0,8,0,0,6,5,2] [] Required := by
  refine advance 13 15 ?_ step28826
  decide +kernel

end Pure17L181
