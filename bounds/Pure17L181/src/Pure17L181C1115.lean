import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step90714 : Forces 17 181 15 [1,3,0,0,12,0,10,0,9,0,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41ca92628f34618830c2),(4,p 0x861418b3662925cb41ca90628f34618830c2),(12,p 0x861398b3662925ca41c990628f34518828c2),(8,p 0x85b318b325a9254941c88e628b24418820c2),(4,p 0x6d9318b2e529244841c78c62891c318818c2),(2,p 0x6cc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step90715 : Forces 17 181 15 [1,3,14,0,12,0,10,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x366318294a1084063182108)] ?_
  decide +kernel

theorem step114386 : Forces 17 181 16 [1,3,0,14,12,0,10,0,9,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e549314398834618830c2),(4,p 0x430a0c59b31492e5a0e548314398834618830c2),(12,p 0x4309cc59b31492e520e4c8314398834518828c2),(8,p 0x216cc62cc96a495250722398a24418820c2),(4,p 0x1b64c62cb94a49121071e318a1c318818c2),(2,p 0x1b318c14a508420318c1c318818c2)] ?_
  decide +kernel

theorem step114387 : Forces 17 181 16 [1,3,15,14,12,0,10,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a508420318c)] ?_
  decide +kernel

theorem step145097 : Forces 17 181 17 [1,3,0,14,12,15,10,0,9,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step145098 : Forces 17 181 17 [1,3,16,14,12,15,10,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 10005 [(556,p 0x10c2831664c524b948389418420a),(138,p 0x859318b2e5a924c941c420c),(695,p 0x42c98c5972d4926420e),(1667,p 0x18c60a5284210)] ?_
  decide +kernel

theorem step145099 : Forces 17 181 17 [1,3,0,14,12,15,10,16,9,0,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step145100 : Forces 17 181 17 [1,3,0,14,12,15,10,0,9,16,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step167664 : Forces 17 181 18 [1,3,0,14,12,15,10,0,9,0,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step167665 : Forces 17 181 18 [1,3,17,14,12,15,10,0,9,0,8,16,0,6,5,2] [] Required := by
  refine priced 12 [(1,p 0x8506b0835664c524b9683894184a0a)] ?_
  decide +kernel

theorem step167666 : Forces 17 181 18 [1,3,0,14,12,15,10,17,9,0,8,16,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 26 ?_
  decide +kernel

theorem step167667 : Forces 17 181 18 [1,3,0,14,12,15,10,0,9,17,8,16,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 41 ?_
  decide +kernel

theorem step167668 : Forces 17 181 18 [1,3,0,14,12,15,10,0,9,0,8,16,17,6,5,2] [] Required := by
  refine collision 3 6 10 13 41 ?_
  decide +kernel

theorem step145101 : Forces 17 181 17 [1,3,0,14,12,15,10,0,9,0,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step167664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167666⟩, True.intro⟩, step167667⟩, True.intro⟩, True.intro⟩, step167668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145102 : Forces 17 181 17 [1,3,0,14,12,15,10,0,9,0,8,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step114388 : Forces 17 181 16 [1,3,0,14,12,15,10,0,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145099⟩, True.intro⟩, step145100⟩, True.intro⟩, step145101⟩, step145102⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114389 : Forces 17 181 16 [1,3,0,14,12,0,10,15,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(909,p 0x2184e62cc98a48b520528e4c831439882c518828c2),(152,p 0x42c98c5972d491e318a24418820c2),(303,p 0x36c98c59729491e318a1c318818c2)] ?_
  decide +kernel

theorem step145103 : Forces 17 181 17 [1,3,0,14,12,0,10,0,9,15,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step145104 : Forces 17 181 17 [1,3,16,14,12,0,10,0,9,15,8,0,0,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x42c98c59321071e318a),(1,p 0x18c608420318c)] ?_
  decide +kernel

theorem step145105 : Forces 17 181 17 [1,3,0,14,12,16,10,0,9,15,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 26 ?_
  decide +kernel

theorem step145106 : Forces 17 181 17 [1,3,0,14,12,0,10,16,9,15,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 26 ?_
  decide +kernel

theorem step145107 : Forces 17 181 17 [1,3,0,14,12,0,10,0,9,15,8,16,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step145108 : Forces 17 181 17 [1,3,0,14,12,0,10,0,9,15,8,0,16,6,5,2] [] Required := by
  refine priced 10002 [(667,p 0x85062c631431892e5a0e4c831439882c518828c2),(666,p 0xd98c59325071e398a24418820c2)] ?_
  decide +kernel

theorem step114390 : Forces 17 181 16 [1,3,0,14,12,0,10,0,9,15,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145104⟩, True.intro⟩, True.intro⟩, step145105⟩, True.intro⟩, step145106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145107⟩, step145108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114391 : Forces 17 181 16 [1,3,0,14,12,0,10,0,9,0,8,15,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x2141ac1ed59931492e520e4c831439882c518828c2),(1,p 0x294a10840631818c6),(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step114392 : Forces 17 181 16 [1,3,0,14,12,0,10,0,9,0,8,0,15,6,5,2] [] Required := by
  refine collision 3 5 12 15 26 ?_
  decide +kernel

theorem step90716 : Forces 17 181 15 [1,3,0,14,12,0,10,0,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114387⟩, True.intro⟩, True.intro⟩, step114388⟩, True.intro⟩, step114389⟩, True.intro⟩, step114390⟩, True.intro⟩, step114391⟩, step114392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114393 : Forces 17 181 16 [1,3,0,0,12,14,10,0,9,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290612828f34618830c2),(4,p 0x430a0c59b31492e5a0e290610828f34618830c2),(12,p 0x4309cc59b31492e520e250610828f34518828c2),(8,p 0x216cc62cc96a495250710830b24418820c2),(4,p 0xdb263165ca52489083891c318818c2),(2,p 0x366318294a1084091c318818c2)] ?_
  decide +kernel

theorem step114394 : Forces 17 181 16 [1,3,15,0,12,14,10,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a5084202108)] ?_
  decide +kernel

theorem step145109 : Forces 17 181 17 [1,3,0,15,12,14,10,0,9,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step145110 : Forces 17 181 17 [1,3,16,15,12,14,10,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 10005 [(556,p 0x10c2831664c524b948389418420a),(138,p 0x859318b2e5a924c941c420c),(695,p 0x42c98c5972d4926420e),(1667,p 0x18c60a5284210)] ?_
  decide +kernel

theorem step145111 : Forces 17 181 17 [1,3,0,15,12,14,10,16,9,0,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step145112 : Forces 17 181 17 [1,3,0,15,12,14,10,0,9,16,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step145113 : Forces 17 181 17 [1,3,0,15,12,14,10,0,9,0,8,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step145114 : Forces 17 181 17 [1,3,0,15,12,14,10,0,9,0,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step114395 : Forces 17 181 16 [1,3,0,15,12,14,10,0,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145111⟩, True.intro⟩, step145112⟩, True.intro⟩, step145113⟩, step145114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114396 : Forces 17 181 16 [1,3,0,0,12,14,10,15,9,0,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step114397 : Forces 17 181 16 [1,3,0,0,12,14,10,0,9,15,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step145115 : Forces 17 181 17 [1,3,0,0,12,14,10,0,9,0,8,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(4,p 0x2141ac20d59b31492e5a0e290610828f34618830c2),(12,p 0x2141ac1cd59b31492e520e250610828f34518828c2),(8,p 0x84d6b0c96a495250710830b24418820c2),(4,p 0x6b5a5ca52489083891c318818c2),(2,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step167669 : Forces 17 181 18 [1,3,16,0,12,14,10,0,9,0,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a4992d0714830941478c41862083102),(4,p 0x10a0d6106acd98a4972d0714830841478c41862083102),(12,p 0x10a0d60e6acd98a497290712830841478c41852082902),(8,p 0x426b5864b524a92838841858841842082102),(4,p 0x35ad2e529244841c2108),(2,p 0x35ad14a5084202108)] ?_
  decide +kernel

theorem step167670 : Forces 17 181 18 [1,3,16,17,12,14,10,0,9,0,8,15,0,6,5,2] [] Required := by
  refine collision 1 4 4 7 36 ?_
  decide +kernel

theorem step167671 : Forces 17 181 18 [1,3,16,0,12,14,10,17,9,0,8,15,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step167672 : Forces 17 181 18 [1,3,16,0,12,14,10,0,9,17,8,15,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step167673 : Forces 17 181 18 [1,3,16,0,12,14,10,0,9,0,8,15,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step145116 : Forces 17 181 17 [1,3,16,0,12,14,10,0,9,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step167669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167670⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167671⟩, True.intro⟩, step167672⟩, True.intro⟩, True.intro⟩, step167673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167674 : Forces 17 181 18 [1,3,0,16,12,14,10,0,9,0,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step167675 : Forces 17 181 18 [1,3,17,16,12,14,10,0,9,0,8,15,0,6,5,2] [] Required := by
  refine collision 1 4 4 7 36 ?_
  decide +kernel

theorem step167676 : Forces 17 181 18 [1,3,0,16,12,14,10,17,9,0,8,15,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step167677 : Forces 17 181 18 [1,3,0,16,12,14,10,0,9,17,8,15,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step167678 : Forces 17 181 18 [1,3,0,16,12,14,10,0,9,0,8,15,17,6,5,2] [] Required := by
  refine collision 3 5 12 15 28 ?_
  decide +kernel

theorem step145117 : Forces 17 181 17 [1,3,0,16,12,14,10,0,9,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step167674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167676⟩, True.intro⟩, step167677⟩, True.intro⟩, True.intro⟩, step167678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145118 : Forces 17 181 17 [1,3,0,0,12,14,10,16,9,0,8,15,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step145119 : Forces 17 181 17 [1,3,0,0,12,14,10,0,9,16,8,15,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step145120 : Forces 17 181 17 [1,3,0,0,12,14,10,0,9,0,8,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290612828f34618830c2),(4,p 0x1b31492e5a0e290610828f34618830c2),(12,p 0x1b31492e520e250610828f34518828c2),(8,p 0xc96a495250710830b24418820c2),(4,p 0x5ca52489083891c318818c2),(2,p 0x294a1084091c318818c2)] ?_
  decide +kernel

theorem step114398 : Forces 17 181 16 [1,3,0,0,12,14,10,0,9,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step145115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145116⟩, step145117⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145118⟩, True.intro⟩, step145119⟩, True.intro⟩, True.intro⟩, step145120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114399 : Forces 17 181 16 [1,3,0,0,12,14,10,0,9,0,8,0,15,6,5,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step90717 : Forces 17 181 15 [1,3,0,0,12,14,10,0,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114394⟩, step114395⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114396⟩, True.intro⟩, step114397⟩, True.intro⟩, step114398⟩, step114399⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90718 : Forces 17 181 15 [1,3,0,0,12,0,10,14,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x4309cc599314916a40a51c990628f2c518828c2),(834,p 0xeb263165ca52478c628b1c318818c2)] ?_
  decide +kernel

theorem step114400 : Forces 17 181 16 [1,3,0,0,12,0,10,0,9,14,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step114401 : Forces 17 181 16 [1,3,15,0,12,0,10,0,9,14,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step145121 : Forces 17 181 17 [1,3,0,15,12,0,10,0,9,14,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step145122 : Forces 17 181 17 [1,3,16,15,12,0,10,0,9,14,8,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 31 ?_
  decide +kernel

theorem step167679 : Forces 17 181 18 [1,3,0,15,12,16,10,0,9,14,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step167680 : Forces 17 181 18 [1,3,17,15,12,16,10,0,9,14,8,0,0,6,5,2] [] Required := by
  refine priced 10000 [(1667,p 0x859318b26420e),(1666,p 0x759318b26420e)] ?_
  decide +kernel

theorem step167681 : Forces 17 181 18 [1,3,0,15,12,16,10,17,9,14,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 26 ?_
  decide +kernel

theorem step175870 : Forces 17 181 19 [1,3,0,15,12,16,10,0,9,14,8,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step175871 : Forces 17 181 19 [1,3,18,15,12,16,10,0,9,14,8,17,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 22 ?_
  decide +kernel

theorem step175872 : Forces 17 181 19 [1,3,0,15,12,16,10,18,9,14,8,17,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 27 ?_
  decide +kernel

theorem step175873 : Forces 17 181 19 [1,3,0,15,12,16,10,0,9,14,8,17,18,6,5,2] [] Required := by
  refine collision 8 11 12 16 31 ?_
  decide +kernel

theorem step167682 : Forces 17 181 18 [1,3,0,15,12,16,10,0,9,14,8,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step175870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167683 : Forces 17 181 18 [1,3,0,15,12,16,10,0,9,14,8,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step145123 : Forces 17 181 17 [1,3,0,15,12,16,10,0,9,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167681⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167682⟩, step167683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145124 : Forces 17 181 17 [1,3,0,15,12,0,10,16,9,14,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(909,p 0x4309cc58c62863124c831439882c518828c2),(152,p 0x216cc62c631444731431882c518828c2),(151,p 0x6d9318b1e318a1c318818c2)] ?_
  decide +kernel

theorem step167684 : Forces 17 181 18 [1,3,0,15,12,0,10,0,9,14,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e549314398834618830c2),(4,p 0x8506b0835635aa2e5a0e548314398834618830c2),(12,p 0x8506b0735635aa2e520e4c8314398834518828c2),(8,p 0x109ad615250722398a24418820c2),(4,p 0x1ad69121071e318a1c318818c2),(2,p 0x1ad688420318c1c318818c2)] ?_
  decide +kernel

theorem step167685 : Forces 17 181 18 [1,3,17,15,12,0,10,0,9,14,8,16,0,6,5,2] [] Required := by
  refine collision 1 5 8 12 47 ?_
  decide +kernel

theorem step167686 : Forces 17 181 18 [1,3,0,15,12,17,10,0,9,14,8,16,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 27 ?_
  decide +kernel

theorem step167687 : Forces 17 181 18 [1,3,0,15,12,0,10,17,9,14,8,16,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 27 ?_
  decide +kernel

theorem step167688 : Forces 17 181 18 [1,3,0,15,12,0,10,0,9,14,8,16,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step145125 : Forces 17 181 17 [1,3,0,15,12,0,10,0,9,14,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step167684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167685⟩, True.intro⟩, True.intro⟩, step167686⟩, True.intro⟩, step167687⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145126 : Forces 17 181 17 [1,3,0,15,12,0,10,0,9,14,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step114402 : Forces 17 181 16 [1,3,0,15,12,0,10,0,9,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145122⟩, True.intro⟩, True.intro⟩, step145123⟩, True.intro⟩, step145124⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145125⟩, step145126⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145127 : Forces 17 181 17 [1,3,0,0,12,15,10,0,9,14,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290612828f34618830c2),(4,p 0x2185062c6b1431892e5a0e290610828f34618830c2),(12,p 0x2184e62c6b1431892e520e250610828f34518828c2),(8,p 0x85b318b18c515250710830b24418820c2),(4,p 0x1b64c62c89083891c318818c2),(2,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step145128 : Forces 17 181 17 [1,3,16,0,12,15,10,0,9,14,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6084202108)] ?_
  decide +kernel

theorem step167689 : Forces 17 181 18 [1,3,0,16,12,15,10,0,9,14,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step167690 : Forces 17 181 18 [1,3,17,16,12,15,10,0,9,14,8,0,0,6,5,2] [] Required := by
  refine collision 0 4 4 7 37 ?_
  decide +kernel

theorem step167691 : Forces 17 181 18 [1,3,0,16,12,15,10,17,9,14,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 27 ?_
  decide +kernel

theorem step167692 : Forces 17 181 18 [1,3,0,16,12,15,10,0,9,14,8,17,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step167693 : Forces 17 181 18 [1,3,0,16,12,15,10,0,9,14,8,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 15 28 ?_
  decide +kernel

theorem step145129 : Forces 17 181 17 [1,3,0,16,12,15,10,0,9,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167690⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167691⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167692⟩, step167693⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145130 : Forces 17 181 17 [1,3,0,0,12,15,10,16,9,14,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step167694 : Forces 17 181 18 [1,3,0,0,12,15,10,0,9,14,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step167695 : Forces 17 181 18 [1,3,17,0,12,15,10,0,9,14,8,16,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step175874 : Forces 17 181 19 [1,3,0,17,12,15,10,0,9,14,8,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step175875 : Forces 17 181 19 [1,3,18,17,12,15,10,0,9,14,8,16,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 38 ?_
  decide +kernel

theorem step175876 : Forces 17 181 19 [1,3,0,17,12,15,10,18,9,14,8,16,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 27 ?_
  decide +kernel

theorem step175877 : Forces 17 181 19 [1,3,0,17,12,15,10,0,9,14,8,16,18,6,5,2] [] Required := by
  refine collision 8 11 12 16 31 ?_
  decide +kernel

theorem step167696 : Forces 17 181 18 [1,3,0,17,12,15,10,0,9,14,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step175874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175877⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167697 : Forces 17 181 18 [1,3,0,0,12,15,10,17,9,14,8,16,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 27 ?_
  decide +kernel

theorem step167698 : Forces 17 181 18 [1,3,0,0,12,15,10,0,9,14,8,16,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step145131 : Forces 17 181 17 [1,3,0,0,12,15,10,0,9,14,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step167694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167695⟩, step167696⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145132 : Forces 17 181 17 [1,3,0,0,12,15,10,0,9,14,8,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step114403 : Forces 17 181 16 [1,3,0,0,12,15,10,0,9,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145128⟩, step145129⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145130⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145131⟩, step145132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114404 : Forces 17 181 16 [1,3,0,0,12,0,10,15,9,14,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x861398b18c50c624990628f2c518828c2),(834,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step114405 : Forces 17 181 16 [1,3,0,0,12,0,10,0,9,14,8,15,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step114406 : Forces 17 181 16 [1,3,0,0,12,0,10,0,9,14,8,0,15,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x10a0c58e62863125cb41c990628f2c518828c2),(1250,p 0x3263164c841c78c628b1c318818c2),(833,p 0x32631644841c78c62891c318818c2)] ?_
  decide +kernel

theorem step90719 : Forces 17 181 15 [1,3,0,0,12,0,10,0,9,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114401⟩, step114402⟩, True.intro⟩, step114403⟩, True.intro⟩, step114404⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114405⟩, step114406⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114407 : Forces 17 181 16 [1,3,0,0,12,0,10,0,9,0,8,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41ca92628f34618830c2),(4,p 0x42835841ab3662925cb41ca90628f34618830c2),(12,p 0x42835839ab3662925ca41c990628f34518828c2),(8,p 0x2135ac325a9254941c88e628b24418820c2),(4,p 0x35ad2e529244841c78c62891c318818c2),(2,p 0xd6b4529421080c63091c318818c2)] ?_
  decide +kernel

theorem step114408 : Forces 17 181 16 [1,3,15,0,12,0,10,0,9,0,8,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a294a1084063182108)] ?_
  decide +kernel

theorem step114409 : Forces 17 181 16 [1,3,0,15,12,0,10,0,9,0,8,14,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x2141ac1ed59931492e520e4c831439882c518828c2),(1,p 0x294a10840631818c6),(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step145133 : Forces 17 181 17 [1,3,0,0,12,15,10,0,9,0,8,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(4,p 0x2141ac20d59b31492e5a0e290610828f34618830c2),(12,p 0x2141ac1cd59b31492e520e250610828f34518828c2),(8,p 0x84d6b0c96a495250710830b24418820c2),(4,p 0x6b5a5ca52489083891c318818c2),(2,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step145134 : Forces 17 181 17 [1,3,16,0,12,15,10,0,9,0,8,14,0,6,5,2] [] Required := by
  refine priced 9997 [(833,p 0x10a0d6106acc98a497290712830841478a41852082902),(1667,p 0x14a5084202108)] ?_
  decide +kernel

theorem step145135 : Forces 17 181 17 [1,3,0,16,12,15,10,0,9,0,8,14,0,6,5,2] [] Required := by
  refine priced 9997 [(833,p 0x8506b0835664c524b948389418420a34518828c2),(1667,p 0x14a50842018c6)] ?_
  decide +kernel

theorem step145136 : Forces 17 181 17 [1,3,0,0,12,15,10,16,9,0,8,14,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step145137 : Forces 17 181 17 [1,3,0,0,12,15,10,0,9,16,8,14,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step145138 : Forces 17 181 17 [1,3,0,0,12,15,10,0,9,0,8,14,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step114410 : Forces 17 181 16 [1,3,0,0,12,15,10,0,9,0,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step145133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145134⟩, step145135⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145136⟩, True.intro⟩, step145137⟩, True.intro⟩, True.intro⟩, step145138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114411 : Forces 17 181 16 [1,3,0,0,12,0,10,15,9,0,8,14,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x2141ac1ed599314916a40a51c990628f2c518828c2),(834,p 0x6b5a5ca52478c628b1c318818c2)] ?_
  decide +kernel

theorem step145139 : Forces 17 181 17 [1,3,0,0,12,0,10,0,9,15,8,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step145140 : Forces 17 181 17 [1,3,16,0,12,0,10,0,9,15,8,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step145141 : Forces 17 181 17 [1,3,0,16,12,0,10,0,9,15,8,14,0,6,5,2] [] Required := by
  refine priced 9997 [(833,p 0x42835841ab2e520e4c831439882c518828c2),(1667,p 0x10840631818c6),(833,p 0x631818c6)] ?_
  decide +kernel

theorem step167699 : Forces 17 181 18 [1,3,0,0,12,16,10,0,9,15,8,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step175878 : Forces 17 181 19 [1,3,17,0,12,16,10,0,9,15,8,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad5192d0714830941478c41862083102),(4,p 0x42835841ab1ad5172d0714830841478c41862083102),(12,p 0x42835839ab1ad517290712830841478c41852082902),(8,p 0x84d6b0a92838841858841842082102),(4,p 0x6b5a44841c2108),(2,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step175879 : Forces 17 181 19 [1,3,17,18,12,16,10,0,9,15,8,14,0,6,5,2] [] Required := by
  refine collision 3 6 8 12 46 ?_
  decide +kernel

theorem step175880 : Forces 17 181 19 [1,3,17,0,12,16,10,18,9,15,8,14,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 37 ?_
  decide +kernel

theorem step175881 : Forces 17 181 19 [1,3,17,0,12,16,10,0,9,15,8,14,18,6,5,2] [] Required := by
  refine collision 8 10 12 14 24 ?_
  decide +kernel

theorem step167700 : Forces 17 181 18 [1,3,17,0,12,16,10,0,9,15,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step175878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175879⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175881⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175882 : Forces 17 181 19 [1,3,0,17,12,16,10,0,9,15,8,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step175883 : Forces 17 181 19 [1,3,18,17,12,16,10,0,9,15,8,14,0,6,5,2] [] Required := by
  refine collision 0 3 10 12 22 ?_
  decide +kernel

theorem step175884 : Forces 17 181 19 [1,3,0,17,12,16,10,18,9,15,8,14,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 37 ?_
  decide +kernel

theorem step175885 : Forces 17 181 19 [1,3,0,17,12,16,10,0,9,15,8,14,18,6,5,2] [] Required := by
  refine collision 3 5 12 15 29 ?_
  decide +kernel

theorem step167701 : Forces 17 181 18 [1,3,0,17,12,16,10,0,9,15,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step175882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175885⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167702 : Forces 17 181 18 [1,3,0,0,12,16,10,17,9,15,8,14,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 26 ?_
  decide +kernel

theorem step167703 : Forces 17 181 18 [1,3,0,0,12,16,10,0,9,15,8,14,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step145142 : Forces 17 181 17 [1,3,0,0,12,16,10,0,9,15,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step167699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167700⟩, step167701⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145143 : Forces 17 181 17 [1,3,0,0,12,0,10,16,9,15,8,14,0,6,5,2] [] Required := by
  refine priced 9999 [(714,p 0x2141ac20d58d6a8990628f34518828c2),(715,p 0xd6b478c628b1c318818c2),(714,p 0x18c61218c6)] ?_
  decide +kernel

theorem step145144 : Forces 17 181 17 [1,3,0,0,12,0,10,0,9,15,8,14,16,6,5,2] [] Required := by
  refine collision 10 12 12 14 22 ?_
  decide +kernel

theorem step114412 : Forces 17 181 16 [1,3,0,0,12,0,10,0,9,15,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step145139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145140⟩, step145141⟩, True.intro⟩, step145142⟩, True.intro⟩, step145143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145144⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114413 : Forces 17 181 16 [1,3,0,0,12,0,10,0,9,0,8,14,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x36629264b41ca92628f34618830c2),(4,p 0x3662925cb41ca90628f34618830c2),(12,p 0x3662925ca41c990628f34518828c2),(8,p 0x325a9254941c88e628b24418820c2),(4,p 0x2e529244841c78c62891c318818c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step90720 : Forces 17 181 15 [1,3,0,0,12,0,10,0,9,0,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step114407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114408⟩, step114409⟩, True.intro⟩, step114410⟩, True.intro⟩, step114411⟩, True.intro⟩, step114412⟩, True.intro⟩, True.intro⟩, step114413⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90721 : Forces 17 181 15 [1,3,0,0,12,0,10,0,9,0,8,0,14,6,5,2] [] Required := by
  refine priced 10001 [(69,p 0x21418b3662925cb41c992628f34618830c2),(278,p 0x21418b3262925cb41c992628f34618830c2),(70,p 0x21418b3262925ca41c990628f2c518828c2),(139,p 0x21398b325a925ca41c990628f2c518828c2),(69,p 0x21398b325a925ca41c88e628d2c518828c2),(69,p 0x1b318b2e5a924c941c78e628b24418820c2),(903,p 0x1b318b2e5a924c841c78c628b1c318818c2),(70,p 0x19318b2e5a924c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step71718 : Forces 17 181 14 [1,3,0,0,12,0,10,0,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90715⟩, step90716⟩, True.intro⟩, step90717⟩, True.intro⟩, step90718⟩, True.intro⟩, step90719⟩, True.intro⟩, step90720⟩, step90721⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53723 : Forces 17 181 13 [1,3,0,0,12,0,10,0,9,0,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71718
  decide +kernel

end Pure17L181
