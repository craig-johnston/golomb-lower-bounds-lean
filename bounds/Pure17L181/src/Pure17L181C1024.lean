import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step53126 : Forces 17 181 13 [1,3,0,0,10,0,0,0,8,0,9,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c283166cc524caea92628f34618830c2),(4,p 0x10c283166cc524baea90628f34618830c2),(12,p 0x10c273166cc524baa990628f34518828c2),(8,p 0x10b6631664b524aa688e628b24418820c2),(4,p 0xdb263165ca5248a278c62891c318818c2),(2,p 0x366318294a2278c63091c318818c2)] ?_
  decide +kernel

theorem step53127 : Forces 17 181 13 [1,3,12,0,10,0,0,0,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a5113c63182108)] ?_
  decide +kernel

theorem step53128 : Forces 17 181 13 [1,3,0,12,10,0,0,0,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(169,p 0x861418b366292657549314398834618830c2),(339,p 0x861398b3262925d54c8314398834518828c2),(339,p 0x861398b3262925d54c731439882c518828c2),(170,p 0x85d318b325a925d344731431882c518828c2),(339,p 0x294a1e318c),(169,p 0xa528318c)] ?_
  decide +kernel

theorem step53129 : Forces 17 181 13 [1,3,0,0,10,12,0,0,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x861418b3662925d728e612728f34618830c2),(666,p 0x3ac98c59729492678e730b1c318818c2)] ?_
  decide +kernel

theorem step89226 : Forces 17 181 15 [1,3,0,0,10,0,12,0,8,0,9,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41ca92628f34618830c2),(4,p 0x861418b3662925cb41ca90628f34618830c2),(12,p 0x861398b3662925ca41c990628f34518828c2),(8,p 0x85b318b325a9254941c88e628b24418820c2),(4,p 0x6d9318b2e529244841c78c62891c318818c2),(2,p 0x6cc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step89227 : Forces 17 181 15 [1,3,14,0,10,0,12,0,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x366318294a1084063182108)] ?_
  decide +kernel

theorem step89228 : Forces 17 181 15 [1,3,0,14,10,0,12,0,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x4309cc59931492e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step111138 : Forces 17 181 16 [1,3,0,0,10,14,12,0,8,0,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290612828f34618830c2),(4,p 0x430a0c59b31492e5a0e290610828f34618830c2),(12,p 0x4309cc59b31492e520e250610828f34518828c2),(8,p 0x216cc62cc96a495250710830b24418820c2),(4,p 0xdb263165ca52489083891c318818c2),(2,p 0x366318294a1084091c318818c2)] ?_
  decide +kernel

theorem step111139 : Forces 17 181 16 [1,3,15,0,10,14,12,0,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a5084202108)] ?_
  decide +kernel

theorem step111140 : Forces 17 181 16 [1,3,0,15,10,14,12,0,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 12 [(1,p 0x10c2831664c524b9683894184a0a34618830c2)] ?_
  decide +kernel

theorem step111141 : Forces 17 181 16 [1,3,0,0,10,14,12,15,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x861398b3262922d4814a38f2c518828c2),(834,p 0x1d64c62cb94a48b1c318818c2)] ?_
  decide +kernel

theorem step111142 : Forces 17 181 16 [1,3,0,0,10,14,12,0,8,15,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step111143 : Forces 17 181 16 [1,3,0,0,10,14,12,0,8,0,9,15,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step111144 : Forces 17 181 16 [1,3,0,0,10,14,12,0,8,0,9,0,15,6,5,2] [] Required := by
  refine collision 5 7 12 15 26 ?_
  decide +kernel

theorem step89229 : Forces 17 181 15 [1,3,0,0,10,14,12,0,8,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111139⟩, step111140⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111141⟩, True.intro⟩, step111142⟩, True.intro⟩, step111143⟩, step111144⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89230 : Forces 17 181 15 [1,3,0,0,10,0,12,14,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x4309cc599314916a40a51c990628f2c518828c2),(834,p 0xeb263165ca52478c628b1c318818c2)] ?_
  decide +kernel

theorem step111145 : Forces 17 181 16 [1,3,0,0,10,0,12,0,8,14,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step111146 : Forces 17 181 16 [1,3,15,0,10,0,12,0,8,14,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step140369 : Forces 17 181 17 [1,3,0,15,10,0,12,0,8,14,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step140370 : Forces 17 181 17 [1,3,16,15,10,0,12,0,8,14,9,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 31 ?_
  decide +kernel

theorem step163769 : Forces 17 181 18 [1,3,0,15,10,16,12,0,8,14,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step163770 : Forces 17 181 18 [1,3,17,15,10,16,12,0,8,14,9,0,0,6,5,2] [] Required := by
  refine priced 5 [(1,p 0x10b66316318a2a4a0e)] ?_
  decide +kernel

theorem step163771 : Forces 17 181 18 [1,3,0,15,10,16,12,17,8,14,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step163772 : Forces 17 181 18 [1,3,0,15,10,16,12,0,8,14,9,17,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step163773 : Forces 17 181 18 [1,3,0,15,10,16,12,0,8,14,9,0,17,6,5,2] [] Required := by
  refine collision 5 7 12 15 28 ?_
  decide +kernel

theorem step140371 : Forces 17 181 17 [1,3,0,15,10,16,12,0,8,14,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step163769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163770⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163771⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163772⟩, step163773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140372 : Forces 17 181 17 [1,3,0,15,10,0,12,16,8,14,9,0,0,6,5,2] [] Required := by
  refine priced 10002 [(909,p 0x4309cc58c62863124c831439882c518828c2),(152,p 0x859318b1e398a24418820c2),(303,p 0x6d9318b1e318a1c318818c2)] ?_
  decide +kernel

theorem step140373 : Forces 17 181 17 [1,3,0,15,10,0,12,0,8,14,9,16,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 25 ?_
  decide +kernel

theorem step140374 : Forces 17 181 17 [1,3,0,15,10,0,12,0,8,14,9,0,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step111147 : Forces 17 181 16 [1,3,0,15,10,0,12,0,8,14,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140370⟩, True.intro⟩, True.intro⟩, step140371⟩, True.intro⟩, step140372⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140373⟩, step140374⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140375 : Forces 17 181 17 [1,3,0,0,10,15,12,0,8,14,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290612828f34618830c2),(4,p 0x2185062c6b1431892e5a0e290610828f34618830c2),(12,p 0x2184e62c6b1431892e520e250610828f34518828c2),(8,p 0x85b318b18c515250710830b24418820c2),(4,p 0x1b64c62c89083891c318818c2),(2,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step140376 : Forces 17 181 17 [1,3,16,0,10,15,12,0,8,14,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6084202108)] ?_
  decide +kernel

theorem step163774 : Forces 17 181 18 [1,3,0,16,10,15,12,0,8,14,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step163775 : Forces 17 181 18 [1,3,17,16,10,15,12,0,8,14,9,0,0,6,5,2] [] Required := by
  refine collision 0 4 4 7 37 ?_
  decide +kernel

theorem step163776 : Forces 17 181 18 [1,3,0,16,10,15,12,17,8,14,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step163777 : Forces 17 181 18 [1,3,0,16,10,15,12,0,8,14,9,17,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step163778 : Forces 17 181 18 [1,3,0,16,10,15,12,0,8,14,9,0,17,6,5,2] [] Required := by
  refine collision 9 11 12 14 23 ?_
  decide +kernel

theorem step140377 : Forces 17 181 17 [1,3,0,16,10,15,12,0,8,14,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step163774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163776⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163777⟩, step163778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140378 : Forces 17 181 17 [1,3,0,0,10,15,12,16,8,14,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x10c27316318a18c48f2c518828c2),(834,p 0x3ac98c58b1c318818c2)] ?_
  decide +kernel

theorem step140379 : Forces 17 181 17 [1,3,0,0,10,15,12,0,8,14,9,16,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step140380 : Forces 17 181 17 [1,3,0,0,10,15,12,0,8,14,9,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 15 27 ?_
  decide +kernel

theorem step111148 : Forces 17 181 16 [1,3,0,0,10,15,12,0,8,14,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140376⟩, step140377⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140378⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140379⟩, step140380⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111149 : Forces 17 181 16 [1,3,0,0,10,0,12,15,8,14,9,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step140381 : Forces 17 181 17 [1,3,0,0,10,0,12,0,8,14,9,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step140382 : Forces 17 181 17 [1,3,16,0,10,0,12,0,8,14,9,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step163779 : Forces 17 181 18 [1,3,0,16,10,0,12,0,8,14,9,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e549314398834618830c2),(4,p 0x8506b0835635aa2e5a0e548314398834618830c2),(12,p 0x8506b0735635aa2e520e4c8314398834518828c2),(8,p 0x109ad615250722398a24418820c2),(4,p 0x1ad69121071e318a1c318818c2),(2,p 0x1ad688420318c1c318818c2)] ?_
  decide +kernel

theorem step163780 : Forces 17 181 18 [1,3,17,16,10,0,12,0,8,14,9,15,0,6,5,2] [] Required := by
  refine collision 1 5 8 12 46 ?_
  decide +kernel

theorem step174396 : Forces 17 181 19 [1,3,0,16,10,17,12,0,8,14,9,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174397 : Forces 17 181 19 [1,3,18,16,10,17,12,0,8,14,9,15,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 38 ?_
  decide +kernel

theorem step174398 : Forces 17 181 19 [1,3,0,16,10,17,12,18,8,14,9,15,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 38 ?_
  decide +kernel

theorem step174399 : Forces 17 181 19 [1,3,0,16,10,17,12,0,8,14,9,15,18,6,5,2] [] Required := by
  refine collision 8 11 12 16 31 ?_
  decide +kernel

theorem step163781 : Forces 17 181 18 [1,3,0,16,10,17,12,0,8,14,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step174396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174399⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163782 : Forces 17 181 18 [1,3,0,16,10,0,12,17,8,14,9,15,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x8506b073564c831439882c518828c2),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step163783 : Forces 17 181 18 [1,3,0,16,10,0,12,0,8,14,9,15,17,6,5,2] [] Required := by
  refine collision 9 11 12 14 23 ?_
  decide +kernel

theorem step140383 : Forces 17 181 17 [1,3,0,16,10,0,12,0,8,14,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step163779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163780⟩, True.intro⟩, True.intro⟩, step163781⟩, True.intro⟩, step163782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163783⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140384 : Forces 17 181 17 [1,3,0,0,10,16,12,0,8,14,9,15,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 38 ?_
  decide +kernel

theorem step140385 : Forces 17 181 17 [1,3,0,0,10,0,12,16,8,14,9,15,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step140386 : Forces 17 181 17 [1,3,0,0,10,0,12,0,8,14,9,15,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step111150 : Forces 17 181 16 [1,3,0,0,10,0,12,0,8,14,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step140381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140382⟩, step140383⟩, True.intro⟩, step140384⟩, True.intro⟩, step140385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140386⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111151 : Forces 17 181 16 [1,3,0,0,10,0,12,0,8,14,9,0,15,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x3263164c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step89231 : Forces 17 181 15 [1,3,0,0,10,0,12,0,8,14,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111146⟩, step111147⟩, True.intro⟩, step111148⟩, True.intro⟩, step111149⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111150⟩, step111151⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111152 : Forces 17 181 16 [1,3,0,0,10,0,12,0,8,0,9,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41ca92628f34618830c2),(4,p 0x42835841ab3662925cb41ca90628f34618830c2),(12,p 0x42835839ab3662925ca41c990628f34518828c2),(8,p 0x2135ac325a9254941c88e628b24418820c2),(4,p 0x35ad2e529244841c78c62891c318818c2),(2,p 0xd6b4529421080c63091c318818c2)] ?_
  decide +kernel

theorem step111153 : Forces 17 181 16 [1,3,15,0,10,0,12,0,8,0,9,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a294a1084063182108)] ?_
  decide +kernel

theorem step111154 : Forces 17 181 16 [1,3,0,15,10,0,12,0,8,0,9,14,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x2141ac1cd59931492e520e4c831439882c518828c2),(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step111155 : Forces 17 181 16 [1,3,0,0,10,15,12,0,8,0,9,14,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac20d59b3149325a0e250612828f34618830c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step111156 : Forces 17 181 16 [1,3,0,0,10,0,12,15,8,0,9,14,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 23 ?_
  decide +kernel

theorem step111157 : Forces 17 181 16 [1,3,0,0,10,0,12,0,8,15,9,14,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step111158 : Forces 17 181 16 [1,3,0,0,10,0,12,0,8,0,9,14,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x36629264b41ca92628f34618830c2),(4,p 0x3662925cb41ca90628f34618830c2),(12,p 0x3662925ca41c990628f34518828c2),(8,p 0x325a9254941c88e628b24418820c2),(4,p 0x2e529244841c78c62891c318818c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step89232 : Forces 17 181 15 [1,3,0,0,10,0,12,0,8,0,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step111152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111153⟩, step111154⟩, True.intro⟩, step111155⟩, True.intro⟩, step111156⟩, True.intro⟩, step111157⟩, True.intro⟩, True.intro⟩, step111158⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89233 : Forces 17 181 15 [1,3,0,0,10,0,12,0,8,0,9,0,14,6,5,2] [] Required := by
  refine priced 9999 [(408,p 0x21418b3662925ca41c992628f34518828c2),(408,p 0x21398b3262925ca41c990628f34518828c2),(408,p 0x318c2e52924c841c78c628b1c318818c2),(205,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step71532 : Forces 17 181 14 [1,3,0,0,10,0,12,0,8,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89227⟩, step89228⟩, True.intro⟩, step89229⟩, True.intro⟩, step89230⟩, True.intro⟩, step89231⟩, True.intro⟩, step89232⟩, step89233⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53130 : Forces 17 181 13 [1,3,0,0,10,0,12,0,8,0,9,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71532
  decide +kernel

theorem step53131 : Forces 17 181 13 [1,3,0,0,10,0,0,12,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(278,p 0x861418b36629231482ea92628f34618830c2),(111,p 0x861418b3262922d482e992628f34618830c2),(333,p 0x861398b3262922d482a990628f2c518828c2),(56,p 0x859318b2e5a9229482678c628b24418820c2),(166,p 0x3ec98c59729492278c628b1c318818c2),(500,p 0x3ac98c59729492268c628b1c318818c2)] ?_
  decide +kernel

theorem step89234 : Forces 17 181 15 [1,3,0,0,10,0,0,0,8,12,9,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624caea92628f34618830c2),(4,p 0x861418b1ac50c624baea90628f34618830c2),(12,p 0x861398b1ac50c624baa990628f34518828c2),(8,p 0x42d98c58c628aa688e628b24418820c2),(4,p 0x1b64c62c8a278c62891c318818c2),(2,p 0x1b318c2278c63091c318818c2)] ?_
  decide +kernel

theorem step89235 : Forces 17 181 15 [1,3,14,0,10,0,0,0,8,12,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6113c63182108)] ?_
  decide +kernel

theorem step111159 : Forces 17 181 16 [1,3,0,14,10,0,0,0,8,12,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d6286312657549314398834618830c2),(4,p 0x430a0c58d62863125d7548314398834618830c2),(12,p 0x4309cc58d62863125d54c8314398834518828c2),(8,p 0x10b66316318a2a9a2398a24418820c2),(4,p 0x6d9318b2289e318a1c318818c2),(2,p 0x6cc63089e318c1c318818c2)] ?_
  decide +kernel

theorem step111160 : Forces 17 181 16 [1,3,15,14,10,0,0,0,8,12,9,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 29 ?_
  decide +kernel

theorem step111161 : Forces 17 181 16 [1,3,0,14,10,15,0,0,8,12,9,0,0,6,5,2] [] Required := by
  refine priced 40 [(2,p 0x2185062c7314318932b94730939439c834618830c2),(1,p 0x2164c62c9a239cc24318818c2),(4,p 0x759318b2639ce1c318818c2)] ?_
  decide +kernel

theorem step140387 : Forces 17 181 17 [1,3,0,14,10,0,15,0,8,12,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step140388 : Forces 17 181 17 [1,3,16,14,10,0,15,0,8,12,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step163784 : Forces 17 181 18 [1,3,0,14,10,16,15,0,8,12,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step163785 : Forces 17 181 18 [1,3,17,14,10,16,15,0,8,12,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step163786 : Forces 17 181 18 [1,3,0,14,10,16,15,17,8,12,9,0,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 40 ?_
  decide +kernel

theorem step163787 : Forces 17 181 18 [1,3,0,14,10,16,15,0,8,12,9,17,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step163788 : Forces 17 181 18 [1,3,0,14,10,16,15,0,8,12,9,0,17,6,5,2] [] Required := by
  refine priced 9999 [(323,p 0x21418b1ac50c624b968389418420a34518828c2),(322,p 0x109cc58c62863125ca41c420c2c518828c2),(1290,p 0x19318b26420e1c318818c2)] ?_
  decide +kernel

theorem step140389 : Forces 17 181 17 [1,3,0,14,10,16,15,0,8,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step163784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163786⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163787⟩, step163788⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140390 : Forces 17 181 17 [1,3,0,14,10,0,15,16,8,12,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 24 ?_
  decide +kernel

theorem step140391 : Forces 17 181 17 [1,3,0,14,10,0,15,0,8,12,9,16,0,6,5,2] [] Required := by
  refine priced 9999 [(370,p 0x8506b0835635aa325a0e549314398834618830c2),(556,p 0x42835835ab2e520e44731431882c518828c2),(185,p 0x6b5a25081a318a1c318818c2)] ?_
  decide +kernel

theorem step140392 : Forces 17 181 17 [1,3,0,14,10,0,15,0,8,12,9,0,16,6,5,2] [] Required := by
  refine collision 8 11 12 16 29 ?_
  decide +kernel

theorem step111162 : Forces 17 181 16 [1,3,0,14,10,0,15,0,8,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140388⟩, True.intro⟩, True.intro⟩, step140389⟩, True.intro⟩, step140390⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140391⟩, step140392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111163 : Forces 17 181 16 [1,3,0,14,10,0,0,15,8,12,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x10c27316318a18c4954c831439882c518828c2),(834,p 0x1d64c62c79a318a1c318818c2),(833,p 0x1e318c)] ?_
  decide +kernel

theorem step111164 : Forces 17 181 16 [1,3,0,14,10,0,0,0,8,12,9,15,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 24 ?_
  decide +kernel

theorem step111165 : Forces 17 181 16 [1,3,0,14,10,0,0,0,8,12,9,0,15,6,5,2] [] Required := by
  refine collision 9 11 12 14 21 ?_
  decide +kernel

theorem step89236 : Forces 17 181 15 [1,3,0,14,10,0,0,0,8,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111160⟩, True.intro⟩, True.intro⟩, step111161⟩, step111162⟩, step111163⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111164⟩, step111165⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89237 : Forces 17 181 15 [1,3,0,0,10,14,0,0,8,12,9,0,0,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x430a0c58e6286b1265728e612728f34618830c2),(416,p 0x216cc62c631455320e60e728d24418820c2),(834,p 0x759318b2678e730b1c318818c2),(416,p 0x739c2108)] ?_
  decide +kernel

theorem step89238 : Forces 17 181 15 [1,3,0,0,10,0,14,0,8,12,9,0,0,6,5,2] [] Required := by
  refine priced 10002 [(244,p 0x430a0c58e6286b1264b41ca92628f34618830c2),(366,p 0x4309cc58c62863125ca41c98e628f2c518828c2),(122,p 0x10b263164c841c78c628b24318818c2),(731,p 0xeb263164c841c78c628b1c318818c2),(366,p 0x3ac98c58942078c628b1c318818c2)] ?_
  decide +kernel

theorem step89239 : Forces 17 181 15 [1,3,0,0,10,0,0,14,8,12,9,0,0,6,5,2] [] Required := by
  refine priced 10006 [(135,p 0x430a0c58e6286b1231882ea92628f34618830c2),(406,p 0x430a0c58d628631231882ea92628f34618830c2),(270,p 0x859318b2278c628b24318818c2),(811,p 0x759318b2268c628b1c318818c2),(540,p 0x739c2108)] ?_
  decide +kernel

theorem step89240 : Forces 17 181 15 [1,3,0,0,10,0,0,0,8,12,9,14,0,6,5,2] [] Required := by
  refine priced 9999 [(190,p 0x42835841ab1cd50d6a4caea92628f34618830c2),(381,p 0x2141ac20d58d6a8caea92628f34618830c2),(191,p 0x10a0d60d6acbaa88e628f2c518828c2),(190,p 0xd6b489e68c628b1c318818c2),(286,p 0x35ad2278c63091c318818c2)] ?_
  decide +kernel

theorem step89241 : Forces 17 181 15 [1,3,0,0,10,0,0,0,8,12,9,0,14,6,5,2] [] Required := by
  refine collision 8 10 12 14 20 ?_
  decide +kernel

theorem step71533 : Forces 17 181 14 [1,3,0,0,10,0,0,0,8,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89235⟩, step89236⟩, True.intro⟩, step89237⟩, step89238⟩, step89239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89240⟩, step89241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53132 : Forces 17 181 13 [1,3,0,0,10,0,0,0,8,12,9,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71533
  decide +kernel

theorem step53133 : Forces 17 181 13 [1,3,0,0,10,0,0,0,8,0,9,12,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x8506b083566cc524cae992628f34618830c2),(370,p 0x1ad69729492278c63091c318818c2),(741,p 0x39ce)] ?_
  decide +kernel

theorem step53134 : Forces 17 181 13 [1,3,0,0,10,0,0,0,8,0,9,0,12,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x4283166cc524baa990628f2c518828c2),(1,p 0x42831664b524ba6990628d2c518828c2),(1,p 0x3263165cb5249a278c628b1c318818c2),(3,p 0x3263165ca5249a278c628b1c318818c2),(1,p 0x63185ca52499e68c628b1c318818c2),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step28782 : Forces 17 181 12 [1,3,0,0,10,0,0,0,8,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step53126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53127⟩, step53128⟩, True.intro⟩, step53129⟩, step53130⟩, step53131⟩, True.intro⟩, step53132⟩, True.intro⟩, step53133⟩, step53134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11896 : Forces 17 181 11 [1,3,0,0,10,0,0,0,8,0,9,0,0,6,5,2] [] Required := by
  refine advance 13 15 ?_ step28782
  decide +kernel

theorem step53135 : Forces 17 181 13 [1,3,0,0,0,10,0,0,8,0,9,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c283166cc524cae51cc4cf34618830c2),(4,p 0x10c283166cc524bae51cc44f34618830c2),(12,p 0x10c273166cc524baa49cc44f34518828c2),(8,p 0x10b6631664b524aa641cc3cb24418820c2),(4,p 0xdb263165ca5248a239cc3491c318818c2),(2,p 0x366318294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step53136 : Forces 17 181 13 [1,3,12,0,0,10,0,0,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a5111ce7162108)] ?_
  decide +kernel

end Pure17L181
