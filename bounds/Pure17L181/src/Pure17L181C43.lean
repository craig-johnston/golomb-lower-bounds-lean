import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step15053 : Forces 17 181 12 [1,3,0,0,9,0,5,0,0,0,7,0,0,10,6,2] [11] Required := by
  refine priced 282 [(4,p 0x10c283166d964b41ca92628f34618830c2),(4,p 0x10c283166d95cb41ca90628f34618830c2),(12,p 0x10c273166d95ca41c990628f34518828c2),(8,p 0x10b6631665754941c88e628b24418820c2),(4,p 0xdb263165d544841c78c62891c318818c2),(2,p 0x36631855321080c63091c318818c2)] ?_
  decide +kernel

theorem step32369 : Forces 17 181 13 [1,3,11,0,9,0,5,0,0,0,7,0,0,10,6,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b36cb25a0e54931478c41862083102),(4,p 0x861418b36cae5a0e54831478c41862083102),(12,p 0x861398b36cae520e4c831478c41852082902),(8,p 0x85b318b32baa4a0e44731458841842082102),(4,p 0x6d9318b2eaa2420e3c63142108),(2,p 0x1b318c2a99084063182108)] ?_
  decide +kernel

theorem step32370 : Forces 17 181 13 [1,3,11,12,9,0,5,0,0,0,7,0,0,10,6,2] [] Required := by
  refine priced 282 [(4,p 0x430a0c59b6592d072a498a1cc40c61863083182),(4,p 0x430a0c59b6572d072a418a1cc40c61863083182),(12,p 0x10c273166d95ca41c99062873103186),(8,p 0x42d98c5995d5250722398a),(4,p 0x36c98c59755121071e318a),(2,p 0xd98c6154c8420318c)] ?_
  decide +kernel

theorem step32371 : Forces 17 181 13 [1,3,11,0,9,12,5,0,0,0,7,0,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6154c84202108)] ?_
  decide +kernel

theorem step32372 : Forces 17 181 13 [1,3,11,0,9,0,5,12,0,0,7,0,0,10,6,2] [] Required := by
  refine priced 10004 [(244,p 0x430a0c59d6cc4a05a4e54931478e41872083902),(732,p 0x42d9ac5995ca4a04a4e44731458a41852082902),(244,p 0x1b64c62ca9294873182108),(1707,p 0x3663185494a4318c)] ?_
  decide +kernel

theorem step57457 : Forces 17 181 14 [1,3,11,0,9,0,5,0,12,0,7,0,0,10,6,2] [13] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e54931478c41862083102),(4,p 0x430a0c59b31492e5a0e54831478c41862083102),(12,p 0x4309cc59b31492e520e4c831478c41852082902),(8,p 0x42d98c5992d492a4a0e44731458841842082102),(4,p 0x36c98c597294922420e3c63142108),(2,p 0x366318294a1084063182108)] ?_
  decide +kernel

theorem step57458 : Forces 17 181 14 [1,3,11,13,9,0,5,0,12,0,7,0,0,10,6,2] [] Required := by
  refine priced 282 [(4,p 0x2185062cd98a4992d072a498a1cc40c61863083182),(4,p 0x2185062cd98a4972d072a418a1cc40c61863083182),(12,p 0x861398b3662925ca41c99062873103186),(8,p 0x216cc62cc96a495250722398a),(4,p 0x1b64c62cb94a49121071e318a),(2,p 0x1b318c14a508420318c)] ?_
  decide +kernel

theorem step57459 : Forces 17 181 14 [1,3,11,0,9,13,5,0,12,0,7,0,0,10,6,2] [] Required := by
  refine collision 5 7 13 16 18 ?_
  decide +kernel

theorem step57460 : Forces 17 181 14 [1,3,11,0,9,0,5,13,12,0,7,0,0,10,6,2] [] Required := by
  refine collision 6 8 13 16 18 ?_
  decide +kernel

theorem step57461 : Forces 17 181 14 [1,3,11,0,9,0,5,0,12,13,7,0,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step57462 : Forces 17 181 14 [1,3,11,0,9,0,5,0,12,0,7,13,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a294a1084063182108)] ?_
  decide +kernel

theorem step57463 : Forces 17 181 14 [1,3,11,0,9,0,5,0,12,0,7,0,13,10,6,2] [] Required := by
  refine priced 9998 [(172,p 0x10a0c59d35492e5a0e54931478e41862083102),(345,p 0x10a0c59b31492e5a0e4c931478c41852082902),(216,p 0xd9ac5972d49264a0e3c731458a41852082902),(689,p 0x3663165cb524992838f1cc5162106),(173,p 0x5294)] ?_
  decide +kernel

theorem step32373 : Forces 17 181 13 [1,3,11,0,9,0,5,0,12,0,7,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step57457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step57458⟩, True.intro⟩, step57459⟩, True.intro⟩, step57460⟩, True.intro⟩, step57461⟩, True.intro⟩, step57462⟩, step57463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32374 : Forces 17 181 13 [1,3,11,0,9,0,5,0,0,12,7,0,0,10,6,2] [] Required := by
  refine priced 9 [(1,p 0x42e9ac58c628baa4a0e44731458a41852082902),(1,p 0x1b64c62caa2420e3c63142108),(1,p 0x3663184c8420318c)] ?_
  decide +kernel

theorem step32375 : Forces 17 181 13 [1,3,11,0,9,0,5,0,0,0,7,12,0,10,6,2] [] Required := by
  refine priced 10003 [(45,p 0x42835841ab42db2620e54931488e41872083902),(270,p 0x42835841ab3acb25a0e4c931488e41872083902),(406,p 0x42835841ab36cae5a0e4c831478c41852082902),(180,p 0x35ad2eaa2420e3c63142108),(676,p 0xaa64210)] ?_
  decide +kernel

theorem step32376 : Forces 17 181 13 [1,3,11,0,9,0,5,0,0,0,7,0,12,10,6,2] [] Required := by
  refine priced 10005 [(31,p 0x21418b36cae5a0e54931488e41872083902),(368,p 0x21418b36cae5a0e4c931478c41852082902),(491,p 0x1d358b32baa4a0e44731458a41852082902),(184,p 0x1b318b2eba64a0e3c731458841842082102),(582,p 0x19318b2eaa2420e3c63142108),(154,p 0x18c6154d121071e318a)] ?_
  decide +kernel

theorem step15054 : Forces 17 181 12 [1,3,11,0,9,0,5,0,0,0,7,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step32369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32370⟩, True.intro⟩, step32371⟩, True.intro⟩, step32372⟩, step32373⟩, step32374⟩, True.intro⟩, step32375⟩, step32376⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15055 : Forces 17 181 12 [1,3,0,11,9,0,5,0,0,0,7,0,0,10,6,2] [] Required := by
  refine priced 10002 [(90,p 0x861418b36cb2620e54931441883c618830c2),(30,p 0x861398b36cae5a0e4c8314398834518828c2),(677,p 0x861398b36cae520e4c8314398834518828c2),(30,p 0x85b318b32cae520e44831439882c518828c2),(105,p 0x85b318b32baa4a0e44831439882c518828c2),(30,p 0x85b318b32baa4a0e44731431882c518828c2),(46,p 0x42d98c5995d5250722398a24418820c2)] ?_
  decide +kernel

theorem step15056 : Forces 17 181 12 [1,3,0,0,9,11,5,0,0,0,7,0,0,10,6,2] [] Required := by
  refine collision 5 7 13 15 16 ?_
  decide +kernel

theorem step15057 : Forces 17 181 12 [1,3,0,0,9,0,5,11,0,0,7,0,0,10,6,2] [] Required := by
  refine collision 6 8 13 15 16 ?_
  decide +kernel

theorem step32377 : Forces 17 181 13 [1,3,0,0,9,0,5,0,11,0,7,0,0,10,6,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41ca92628f34618830c2),(4,p 0x861418b3662925cb41ca90628f34618830c2),(12,p 0x861398b3662925ca41c990628f34518828c2),(8,p 0x85b318b325a9254941c88e628b24418820c2),(4,p 0x6d9318b2e529244841c78c62891c318818c2),(2,p 0x6cc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step32378 : Forces 17 181 13 [1,3,12,0,9,0,5,0,11,0,7,0,0,10,6,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step32379 : Forces 17 181 13 [1,3,0,12,9,0,5,0,11,0,7,0,0,10,6,2] [] Required := by
  refine priced 9999 [(62,p 0x430a0c5a1354932620e5ca31449883c718838c2),(33,p 0x430a0c59d314932620e54931441883c618830c2),(106,p 0x4309cc59b31492e5a0e4c8314398834518828c2),(532,p 0x4309cc59b31492e520e4c8314398834518828c2),(44,p 0x42e9ac59931492e520e4c831439882c518828c2),(16,p 0x42e9ac59931492e520e44731439882c518828c2),(45,p 0x42e9ac5992d492e520e44731439882c518828c2),(86,p 0x42d98c5992d492a4a0e44731439882c518828c2),(60,p 0x42d98c5992d492a4a0e44731431882c518828c2)] ?_
  decide +kernel

theorem step32380 : Forces 17 181 13 [1,3,0,0,9,12,5,0,11,0,7,0,0,10,6,2] [] Required := by
  refine priced 10003 [(222,p 0x430a0c59b3549325a0e290612828f3c718838c2),(222,p 0x430a0c59b31492e5a0e290612828f34618830c2),(223,p 0x430a0c59b31492e5a0e290610828f34618830c2),(222,p 0xfb263165cb524990838b1c318818c2),(222,p 0xeb263165ca52499083891c318818c2)] ?_
  decide +kernel

theorem step32381 : Forces 17 181 13 [1,3,0,0,9,0,5,12,11,0,7,0,0,10,6,2] [] Required := by
  refine priced 10002 [(46,p 0x430a0c59b314916a40b51ca9262933c718838c2),(370,p 0x430a0c59b314916a40b51c992628f2c518828c2),(46,p 0x430a0c599314916a40b51c992628f2c518828c2),(428,p 0x42f9ac599314916a40b51c992628f2c518828c2),(23,p 0x42e9ac5972d4914a40a51c992628f2c518828c2),(456,p 0x366318294a0c63091c318818c2),(46,p 0x318c14a5091c318818c2)] ?_
  decide +kernel

theorem step32382 : Forces 17 181 13 [1,3,0,0,9,0,5,0,11,12,7,0,0,10,6,2] [] Required := by
  refine priced 10001 [(270,p 0x430a0c590628731264c41cb9462913c718838c2),(135,p 0x4309cc58d62863125cb41c990628f2c518828c2),(136,p 0x42e9ac58c62863125cb41c990628f2c518828c2),(540,p 0x216cc62c63144c941c78e628b24418820c2)] ?_
  decide +kernel

theorem step32383 : Forces 17 181 13 [1,3,0,0,9,0,5,0,11,0,7,12,0,10,6,2] [] Required := by
  refine priced 73 [(1,p 0x42835841ab42729264c41cb9462913c718838c2),(1,p 0x42835841ab3a6a9264c41ca92628f3c718838c2),(4,p 0x42835839ab3262925ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step32384 : Forces 17 181 13 [1,3,0,0,9,0,5,0,11,0,7,0,12,10,6,2] [] Required := by
  refine priced 10000 [(714,p 0x21398b3662925ca41c990628f34518828c2),(715,p 0x1b318b2e5a924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step15058 : Forces 17 181 12 [1,3,0,0,9,0,5,0,11,0,7,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step32377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32378⟩, step32379⟩, True.intro⟩, step32380⟩, True.intro⟩, step32381⟩, True.intro⟩, step32382⟩, True.intro⟩, step32383⟩, step32384⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15059 : Forces 17 181 12 [1,3,0,0,9,0,5,0,0,11,7,0,0,10,6,2] [] Required := by
  refine collision 9 11 13 16 18 ?_
  decide +kernel

theorem step15060 : Forces 17 181 12 [1,3,0,0,9,0,5,0,0,0,7,11,0,10,6,2] [] Required := by
  refine collision 10 12 13 16 18 ?_
  decide +kernel

theorem step15061 : Forces 17 181 12 [1,3,0,0,9,0,5,0,0,0,7,0,11,10,6,2] [] Required := by
  refine priced 51 [(1,p 0x4283166d95cb41ca92628f34618830c2),(1,p 0x4283166d95cb41ca90628f34618830c2),(1,p 0x4283166d95cb41c990628f2c518828c2),(3,p 0x366b165d74c941c88e628b24418820c2)] ?_
  decide +kernel

theorem step5578 : Forces 17 181 11 [1,3,0,0,9,0,5,0,0,0,7,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step15053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15054⟩, step15055⟩, True.intro⟩, step15056⟩, True.intro⟩, step15057⟩, step15058⟩, step15059⟩, True.intro⟩, step15060⟩, step15061⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2500 : Forces 17 181 10 [1,3,0,0,0,9,5,0,0,0,7,0,0,0,6,2] [] Required := by
  refine priced 10001 [(476,p 0x430c283167db64b41c5a0c4d13c718838c2),(27,p 0x430b66b1665754941c4a0c44d24418820c2),(26,p 0x430b66b166574c941c4a0c3cb24418820c2),(212,p 0x430b66b166574c941c4a0c3c924418820c2),(26,p 0x430b66b165d74c941c420c3c924418820c2),(27,p 0x430b66b165d54c941c420c3c924418820c2),(53,p 0x430b663165d54c941c420c3c924418820c2),(211,p 0x216cc630aa642102c91c318818c2)] ?_
  decide +kernel

theorem step2501 : Forces 17 181 10 [1,3,0,0,0,0,5,9,0,0,7,0,0,0,6,2] [] Required := by
  refine priced 10004 [(153,p 0x430c2831675931281893974d13c718838c2),(26,p 0x430c283166d92d281693954d13c718838c2),(613,p 0x430c273166d72d2816939344f2c518828c2),(64,p 0x430b66b1665725281293913cb24418820c2),(115,p 0x216d9318b2e992940f2c924318818c2),(255,p 0x216d9318b2e992940f2c91c318818c2),(26,p 0x216cc630b92948f2c91c318818c2)] ?_
  decide +kernel

end Pure17L181
