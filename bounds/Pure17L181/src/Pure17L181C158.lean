import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step35055 : Forces 17 181 13 [1,3,0,0,0,0,10,0,7,0,9,0,0,5,6,2] [12] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c9683954cf34618830c2),(4,p 0x10c283166cc524b96839544f34618830c2),(12,p 0x10c273166cc524b94839344f34518828c2),(8,p 0x10b6631664b524a9283913cb24418820c2),(4,p 0xdb263165ca524890838f3491c318818c2),(2,p 0x366318294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step35056 : Forces 17 181 13 [1,3,12,0,0,0,10,0,7,0,9,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a5084206962108)] ?_
  decide +kernel

theorem step35057 : Forces 17 181 13 [1,3,0,12,0,0,10,0,7,0,9,0,0,5,6,2] [] Required := by
  refine priced 25 [(1,p 0x861398b3262925ca41c9a239482c518828c2),(1,p 0x861398b3262925ca41c99e39482c518828c2),(1,p 0x85b318b325a9254941c89e314824418820c2),(1,p 0xc630529434529418c6),(1,p 0x318c)] ?_
  decide +kernel

theorem step75378 : Forces 17 181 15 [1,3,0,0,12,0,10,0,7,0,9,0,0,5,6,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41ca92628f34618830c2),(4,p 0x861418b3662925cb41ca90628f34618830c2),(12,p 0x861398b3662925ca41c990628f34518828c2),(8,p 0x85b318b325a9254941c88e628b24418820c2),(4,p 0x6d9318b2e529244841c78c62891c318818c2),(2,p 0x6cc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step75379 : Forces 17 181 15 [1,3,14,0,12,0,10,0,7,0,9,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x366318294a1084063182108)] ?_
  decide +kernel

theorem step75380 : Forces 17 181 15 [1,3,0,14,12,0,10,0,7,0,9,0,0,5,6,2] [] Required := by
  refine priced 9999 [(909,p 0x4309cc59931492e520e4c831439882c518828c2),(227,p 0x2164c62cb96a49325071e398a24418820c2),(455,p 0x318c14a50631818c6),(454,p 0xa528318c)] ?_
  decide +kernel

theorem step94507 : Forces 17 181 16 [1,3,0,0,12,14,10,0,7,0,9,0,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290612828f34618830c2),(4,p 0x430a0c59b31492e5a0e290610828f34618830c2),(12,p 0x4309cc59b31492e520e250610828f34518828c2),(8,p 0x216cc62cc96a495250710830b24418820c2),(4,p 0xdb263165ca52489083891c318818c2),(2,p 0x366318294a1084091c318818c2)] ?_
  decide +kernel

theorem step94508 : Forces 17 181 16 [1,3,15,0,12,14,10,0,7,0,9,0,0,5,6,2] [] Required := by
  refine priced 10004 [(455,p 0x2185062cc98a497290712830841478c41852082902),(606,p 0x85b318b2e5a924c941c58841842082102),(530,p 0x759318b2e52924c841c2108),(227,p 0x1d64c62cb94a4884202108),(1212,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step94509 : Forces 17 181 16 [1,3,0,15,12,14,10,0,7,0,9,0,0,5,6,2] [] Required := by
  refine priced 10 [(1,p 0x10c2731664c524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step94510 : Forces 17 181 16 [1,3,0,0,12,14,10,15,7,0,9,0,0,5,6,2] [] Required := by
  refine priced 9998 [(333,p 0x861418b3262922d4816a38f34518828c2),(167,p 0x861398b3262922d4816a38f34518828c2),(333,p 0x861398b3262922d4816a38f2c518828c2),(167,p 0x2164c62cb96a48b24418820c2),(333,p 0x1b64c62cb94a4891c318818c2)] ?_
  decide +kernel

theorem step94511 : Forces 17 181 16 [1,3,0,0,12,14,10,0,7,15,9,0,0,5,6,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step94512 : Forces 17 181 16 [1,3,0,0,12,14,10,0,7,0,9,15,0,5,6,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step94513 : Forces 17 181 16 [1,3,0,0,12,14,10,0,7,0,9,0,15,5,6,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step75381 : Forces 17 181 15 [1,3,0,0,12,14,10,0,7,0,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step94507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94508⟩, step94509⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94510⟩, True.intro⟩, step94511⟩, True.intro⟩, step94512⟩, step94513⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75382 : Forces 17 181 15 [1,3,0,0,12,0,10,14,7,0,9,0,0,5,6,2] [] Required := by
  refine priced 9999 [(952,p 0x4309cc599314916a40b51c990628f2c518828c2),(477,p 0x366318294a0c63091c318818c2)] ?_
  decide +kernel

theorem step75383 : Forces 17 181 15 [1,3,0,0,12,0,10,0,7,14,9,0,0,5,6,2] [] Required := by
  refine priced 9999 [(833,p 0x4309cc58c62863125ca41c98e628f2c518828c2),(834,p 0xeb263164c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step75384 : Forces 17 181 15 [1,3,0,0,12,0,10,0,7,0,9,14,0,5,6,2] [] Required := by
  refine priced 10 [(1,p 0x42835839ab3262925ca41c990628f2c518828c2),(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step75385 : Forces 17 181 15 [1,3,0,0,12,0,10,0,7,0,9,0,14,5,6,2] [] Required := by
  refine priced 10001 [(290,p 0x21418b3662925ca41c992628f34518828c2),(145,p 0x21398b3662925ca41c990628f34518828c2),(290,p 0x21398b325a925ca41c990628f2c518828c2),(434,p 0x1d318b2e5a924c941c88e628b24418820c2),(145,p 0x19318b2e529244841c78c62891c318818c2)] ?_
  decide +kernel

theorem step58566 : Forces 17 181 14 [1,3,0,0,12,0,10,0,7,0,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step75378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75379⟩, step75380⟩, True.intro⟩, step75381⟩, True.intro⟩, step75382⟩, True.intro⟩, step75383⟩, True.intro⟩, step75384⟩, step75385⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35058 : Forces 17 181 13 [1,3,0,0,12,0,10,0,7,0,9,0,0,5,6,2] [] Required := by
  refine advance 13 16 ?_ step58566
  decide +kernel

theorem step75386 : Forces 17 181 15 [1,3,0,0,0,12,10,0,7,0,9,0,0,5,6,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41c520c4cf34618830c2),(4,p 0x861418b3662925cb41c520c44f34618830c2),(12,p 0x861398b3662925ca41c4a0c44f34518828c2),(8,p 0x85b318b325a9254941c420c3cb24418820c2),(4,p 0x36c98c597294922420e3491c318818c2),(2,p 0xd98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step75387 : Forces 17 181 15 [1,3,14,0,0,12,10,0,7,0,9,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x6cc63052942108162108)] ?_
  decide +kernel

theorem step94514 : Forces 17 181 16 [1,3,0,14,0,12,10,0,7,0,9,0,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step94515 : Forces 17 181 16 [1,3,15,14,0,12,10,0,7,0,9,0,0,5,6,2] [] Required := by
  refine priced 9997 [(339,p 0x2185062cc98a49729071283111ca40c51862883142),(169,p 0x2184e62cc98a497290712830f1ca40a51852882942),(509,p 0x42d98c5972d49264a0e21061a2948),(847,p 0x1d64c62cb96a49321071a2948)] ?_
  decide +kernel

theorem step119240 : Forces 17 181 17 [1,3,0,14,15,12,10,0,7,0,9,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step119241 : Forces 17 181 17 [1,3,16,14,15,12,10,0,7,0,9,0,0,5,6,2] [] Required := by
  refine priced 4 [(1,p 0x42c98c5972d49264a0e)] ?_
  decide +kernel

theorem step119242 : Forces 17 181 17 [1,3,0,14,15,12,10,16,7,0,9,0,0,5,6,2] [] Required := by
  refine priced 10001 [(323,p 0x430a0c59b314918a40b51c528c34618830c2),(322,p 0x430a0c59b314916a40b51c528c34618830c2),(323,p 0x10b6631664b524529024418820c2)] ?_
  decide +kernel

theorem step149758 : Forces 17 181 18 [1,3,0,14,15,12,10,0,7,16,9,0,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step149759 : Forces 17 181 18 [1,3,17,14,15,12,10,0,7,16,9,0,0,5,6,2] [] Required := by
  refine priced 10 [(1,p 0x216cc62c631454941c420c),(1,p 0x85b318b264a0e)] ?_
  decide +kernel

theorem step149760 : Forces 17 181 18 [1,3,0,14,15,12,10,17,7,16,9,0,0,5,6,2] [] Required := by
  refine collision 4 6 6 8 27 ?_
  decide +kernel

theorem step170298 : Forces 17 181 19 [1,3,0,14,15,12,10,0,7,16,9,17,0,5,6,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step170299 : Forces 17 181 19 [1,3,18,14,15,12,10,0,7,16,9,17,0,5,6,2] [] Required := by
  refine collision 2 4 8 11 32 ?_
  decide +kernel

theorem step170300 : Forces 17 181 19 [1,3,0,14,15,12,10,18,7,16,9,17,0,5,6,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step170301 : Forces 17 181 19 [1,3,0,14,15,12,10,0,7,16,9,17,18,5,6,2] [] Required := by
  refine collision 3 5 12 15 29 ?_
  decide +kernel

theorem step149761 : Forces 17 181 18 [1,3,0,14,15,12,10,0,7,16,9,17,0,5,6,2] [] Required := by
  refine splitGap ?_ step170298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170299⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170301⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149762 : Forces 17 181 18 [1,3,0,14,15,12,10,0,7,16,9,0,17,5,6,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step119243 : Forces 17 181 17 [1,3,0,14,15,12,10,0,7,16,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step149758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149759⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149760⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149761⟩, step149762⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149763 : Forces 17 181 18 [1,3,0,14,15,12,10,0,7,0,9,16,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step149764 : Forces 17 181 18 [1,3,17,14,15,12,10,0,7,0,9,16,0,5,6,2] [] Required := by
  refine priced 9996 [(833,p 0x8506b0835664c524b9683894184a0a),(834,p 0x5294)] ?_
  decide +kernel

theorem step149765 : Forces 17 181 18 [1,3,0,14,15,12,10,17,7,0,9,16,0,5,6,2] [] Required := by
  refine collision 4 6 6 8 27 ?_
  decide +kernel

theorem step170302 : Forces 17 181 19 [1,3,0,14,15,12,10,0,7,17,9,16,0,5,6,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step170303 : Forces 17 181 19 [1,3,18,14,15,12,10,0,7,17,9,16,0,5,6,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step170304 : Forces 17 181 19 [1,3,0,14,15,12,10,18,7,17,9,16,0,5,6,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step170305 : Forces 17 181 19 [1,3,0,14,15,12,10,0,7,17,9,16,18,5,6,2] [] Required := by
  refine collision 3 5 12 15 29 ?_
  decide +kernel

theorem step149766 : Forces 17 181 18 [1,3,0,14,15,12,10,0,7,17,9,16,0,5,6,2] [] Required := by
  refine splitGap ?_ step170302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170305⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149767 : Forces 17 181 18 [1,3,0,14,15,12,10,0,7,0,9,16,17,5,6,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step119244 : Forces 17 181 17 [1,3,0,14,15,12,10,0,7,0,9,16,0,5,6,2] [] Required := by
  refine splitGap ?_ step149763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149765⟩, True.intro⟩, step149766⟩, True.intro⟩, True.intro⟩, step149767⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119245 : Forces 17 181 17 [1,3,0,14,15,12,10,0,7,0,9,0,16,5,6,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step94516 : Forces 17 181 16 [1,3,0,14,15,12,10,0,7,0,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step119240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119242⟩, True.intro⟩, step119243⟩, True.intro⟩, step119244⟩, step119245⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94517 : Forces 17 181 16 [1,3,0,14,0,12,10,15,7,0,9,0,0,5,6,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step94518 : Forces 17 181 16 [1,3,0,14,0,12,10,0,7,15,9,0,0,5,6,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step119246 : Forces 17 181 17 [1,3,0,14,0,12,10,0,7,0,9,15,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step119247 : Forces 17 181 17 [1,3,16,14,0,12,10,0,7,0,9,15,0,5,6,2] [] Required := by
  refine priced 10 [(1,p 0x10a0d60e6acc98a497290712830f1ca40a51852882942),(1,p 0x14a508420294a)] ?_
  decide +kernel

theorem step149768 : Forces 17 181 18 [1,3,0,14,16,12,10,0,7,0,9,15,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step170306 : Forces 17 181 19 [1,3,17,14,16,12,10,0,7,0,9,15,0,5,6,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a),(4,p 0x8506b083566cc524b96838a418420a),(12,p 0x8506b073566cc524b948389418420a),(8,p 0x2135ac325a9254941c420c),(4,p 0x1ad697294922420e),(2,p 0x1ad68a5284210)] ?_
  decide +kernel

theorem step170307 : Forces 17 181 19 [1,3,17,14,16,12,10,18,7,0,9,15,0,5,6,2] [] Required := by
  refine collision 0 4 6 9 35 ?_
  decide +kernel

theorem step170308 : Forces 17 181 19 [1,3,17,14,16,12,10,0,7,18,9,15,0,5,6,2] [] Required := by
  refine collision 3 6 9 12 42 ?_
  decide +kernel

theorem step170309 : Forces 17 181 19 [1,3,17,14,16,12,10,0,7,0,9,15,18,5,6,2] [] Required := by
  refine collision 2 4 12 16 31 ?_
  decide +kernel

theorem step149769 : Forces 17 181 18 [1,3,17,14,16,12,10,0,7,0,9,15,0,5,6,2] [] Required := by
  refine splitGap ?_ step170306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170307⟩, True.intro⟩, step170308⟩, True.intro⟩, True.intro⟩, step170309⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149770 : Forces 17 181 18 [1,3,0,14,16,12,10,17,7,0,9,15,0,5,6,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step149771 : Forces 17 181 18 [1,3,0,14,16,12,10,0,7,17,9,15,0,5,6,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step149772 : Forces 17 181 18 [1,3,0,14,16,12,10,0,7,0,9,15,17,5,6,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step119248 : Forces 17 181 17 [1,3,0,14,16,12,10,0,7,0,9,15,0,5,6,2] [] Required := by
  refine splitGap ?_ step149768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149770⟩, True.intro⟩, step149771⟩, True.intro⟩, True.intro⟩, step149772⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119249 : Forces 17 181 17 [1,3,0,14,0,12,10,16,7,0,9,15,0,5,6,2] [] Required := by
  refine priced 9999 [(952,p 0x8506b0735664c5245a9029472239482c518828c2),(477,p 0x6b5a5ca524294a1c318818c2)] ?_
  decide +kernel

theorem step149773 : Forces 17 181 18 [1,3,0,14,0,12,10,0,7,16,9,15,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step170310 : Forces 17 181 19 [1,3,17,14,0,12,10,0,7,16,9,15,0,5,6,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad5192d071483131ca40c51862883142),(4,p 0x42835841ab1ad5172d071483111ca40c51862883142),(12,p 0x42835839ab1ad51729071283111ca40c51852882942),(8,p 0x2135ac2a4a0e21061e2948),(4,p 0x6b5a44841c314a),(2,p 0x1ad688420294a)] ?_
  decide +kernel

theorem step170311 : Forces 17 181 19 [1,3,17,14,18,12,10,0,7,16,9,15,0,5,6,2] [] Required := by
  refine collision 4 7 9 12 40 ?_
  decide +kernel

theorem step170312 : Forces 17 181 19 [1,3,17,14,0,12,10,18,7,16,9,15,0,5,6,2] [] Required := by
  refine collision 5 8 9 12 40 ?_
  decide +kernel

theorem step170313 : Forces 17 181 19 [1,3,17,14,0,12,10,0,7,16,9,15,18,5,6,2] [] Required := by
  refine collision 2 4 12 16 31 ?_
  decide +kernel

theorem step149774 : Forces 17 181 18 [1,3,17,14,0,12,10,0,7,16,9,15,0,5,6,2] [] Required := by
  refine splitGap ?_ step170310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170311⟩, True.intro⟩, True.intro⟩, step170312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170314 : Forces 17 181 19 [1,3,0,14,17,12,10,0,7,16,9,15,0,5,6,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step170315 : Forces 17 181 19 [1,3,18,14,17,12,10,0,7,16,9,15,0,5,6,2] [] Required := by
  refine collision 2 4 8 11 32 ?_
  decide +kernel

theorem step170316 : Forces 17 181 19 [1,3,0,14,17,12,10,18,7,16,9,15,0,5,6,2] [] Required := by
  refine collision 5 8 9 12 40 ?_
  decide +kernel

theorem step170317 : Forces 17 181 19 [1,3,0,14,17,12,10,0,7,16,9,15,18,5,6,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step149775 : Forces 17 181 18 [1,3,0,14,17,12,10,0,7,16,9,15,0,5,6,2] [] Required := by
  refine splitGap ?_ step170314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170315⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170316⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170317⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149776 : Forces 17 181 18 [1,3,0,14,0,12,10,17,7,16,9,15,0,5,6,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step149777 : Forces 17 181 18 [1,3,0,14,0,12,10,0,7,16,9,15,17,5,6,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step119250 : Forces 17 181 17 [1,3,0,14,0,12,10,0,7,16,9,15,0,5,6,2] [] Required := by
  refine splitGap ?_ step149773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149774⟩, True.intro⟩, step149775⟩, True.intro⟩, True.intro⟩, step149776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119251 : Forces 17 181 17 [1,3,0,14,0,12,10,0,7,0,9,15,16,5,6,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step94519 : Forces 17 181 16 [1,3,0,14,0,12,10,0,7,0,9,15,0,5,6,2] [] Required := by
  refine splitGap ?_ step119246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119247⟩, True.intro⟩, step119248⟩, True.intro⟩, True.intro⟩, step119249⟩, True.intro⟩, step119250⟩, True.intro⟩, True.intro⟩, step119251⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94520 : Forces 17 181 16 [1,3,0,14,0,12,10,0,7,0,9,0,15,5,6,2] [] Required := by
  refine priced 10001 [(625,p 0x10a0c59931492e520e25062239482c518828c2),(208,p 0xe98c5972d492a4a0e21061e314824418820c2),(625,p 0x64c62cb96a49321071a294824318818c2),(209,p 0x64c62cb96a49321071a29481c318818c2)] ?_
  decide +kernel

theorem step75388 : Forces 17 181 15 [1,3,0,14,0,12,10,0,7,0,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step94514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94515⟩, True.intro⟩, step94516⟩, True.intro⟩, True.intro⟩, step94517⟩, True.intro⟩, step94518⟩, True.intro⟩, step94519⟩, step94520⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94521 : Forces 17 181 16 [1,3,0,0,14,12,10,0,7,0,9,0,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290612828f34618830c2),(4,p 0x430a0c59b31492e5a0e290610828f34618830c2),(12,p 0x4309cc59b31492e520e250610828f34518828c2),(8,p 0x216cc62cc96a495250710830b24418820c2),(4,p 0xdb263165ca52489083891c318818c2),(2,p 0x366318294a1084091c318818c2)] ?_
  decide +kernel

theorem step94522 : Forces 17 181 16 [1,3,15,0,14,12,10,0,7,0,9,0,0,5,6,2] [] Required := by
  refine priced 10004 [(455,p 0x2185062cc98a497290712830841478c41852082902),(606,p 0x85b318b2e5a924c941c58841842082102),(530,p 0x759318b2e52924c841c2108),(227,p 0x1d64c62cb94a4884202108),(1212,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step119252 : Forces 17 181 17 [1,3,0,15,14,12,10,0,7,0,9,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step119253 : Forces 17 181 17 [1,3,16,15,14,12,10,0,7,0,9,0,0,5,6,2] [] Required := by
  refine priced 4 [(1,p 0x42c98c5972d49264a0e)] ?_
  decide +kernel

theorem step119254 : Forces 17 181 17 [1,3,0,15,14,12,10,16,7,0,9,0,0,5,6,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step149778 : Forces 17 181 18 [1,3,0,15,14,12,10,0,7,16,9,0,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step149779 : Forces 17 181 18 [1,3,17,15,14,12,10,0,7,16,9,0,0,5,6,2] [] Required := by
  refine collision 2 4 8 11 32 ?_
  decide +kernel

theorem step149780 : Forces 17 181 18 [1,3,0,15,14,12,10,17,7,16,9,0,0,5,6,2] [] Required := by
  refine priced 9999 [(833,p 0x4309cc58c62863122c518828c2),(278,p 0x216cc62c631424418820c2),(278,p 0xdb263161c318818c2)] ?_
  decide +kernel

theorem step149781 : Forces 17 181 18 [1,3,0,15,14,12,10,0,7,16,9,17,0,5,6,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step149782 : Forces 17 181 18 [1,3,0,15,14,12,10,0,7,16,9,0,17,5,6,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step119255 : Forces 17 181 17 [1,3,0,15,14,12,10,0,7,16,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step149778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149780⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149781⟩, step149782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149783 : Forces 17 181 18 [1,3,0,15,14,12,10,0,7,0,9,16,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step149784 : Forces 17 181 18 [1,3,17,15,14,12,10,0,7,0,9,16,0,5,6,2] [] Required := by
  refine collision 0 4 4 7 36 ?_
  decide +kernel

theorem step149785 : Forces 17 181 18 [1,3,0,15,14,12,10,17,7,0,9,16,0,5,6,2] [] Required := by
  refine priced 9997 [(588,p 0x2141ac20d59b314918a40b51c528c34618830c2),(196,p 0x10a0d6106acc98a48b520528e2c518828c2),(589,p 0xa52818c6)] ?_
  decide +kernel

theorem step149786 : Forces 17 181 18 [1,3,0,15,14,12,10,0,7,17,9,16,0,5,6,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step149787 : Forces 17 181 18 [1,3,0,15,14,12,10,0,7,0,9,16,17,5,6,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step119256 : Forces 17 181 17 [1,3,0,15,14,12,10,0,7,0,9,16,0,5,6,2] [] Required := by
  refine splitGap ?_ step149783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149784⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149785⟩, True.intro⟩, step149786⟩, True.intro⟩, True.intro⟩, step149787⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119257 : Forces 17 181 17 [1,3,0,15,14,12,10,0,7,0,9,0,16,5,6,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step94523 : Forces 17 181 16 [1,3,0,15,14,12,10,0,7,0,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step119252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119254⟩, True.intro⟩, step119255⟩, True.intro⟩, step119256⟩, step119257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94524 : Forces 17 181 16 [1,3,0,0,14,12,10,15,7,0,9,0,0,5,6,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step94525 : Forces 17 181 16 [1,3,0,0,14,12,10,0,7,15,9,0,0,5,6,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step119258 : Forces 17 181 17 [1,3,0,0,14,12,10,0,7,0,9,15,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(4,p 0x2141ac20d59b31492e5a0e290610828f34618830c2),(12,p 0x2141ac1cd59b31492e520e250610828f34518828c2),(8,p 0x84d6b0c96a495250710830b24418820c2),(4,p 0x6b5a5ca52489083891c318818c2),(2,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step149788 : Forces 17 181 18 [1,3,16,0,14,12,10,0,7,0,9,15,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a4992d0714830941478c41862083102),(4,p 0x10a0d6106acd98a4972d0714830841478c41862083102),(12,p 0x10a0d60e6acd98a497290712830841478c41852082902),(8,p 0x426b5864b524a92838841858841842082102),(4,p 0x35ad2e529244841c2108),(2,p 0x35ad14a5084202108)] ?_
  decide +kernel

theorem step149789 : Forces 17 181 18 [1,3,16,17,14,12,10,0,7,0,9,15,0,5,6,2] [] Required := by
  refine collision 1 4 4 7 36 ?_
  decide +kernel

theorem step149790 : Forces 17 181 18 [1,3,16,0,14,12,10,17,7,0,9,15,0,5,6,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step149791 : Forces 17 181 18 [1,3,16,0,14,12,10,0,7,17,9,15,0,5,6,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step149792 : Forces 17 181 18 [1,3,16,0,14,12,10,0,7,0,9,15,17,5,6,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step119259 : Forces 17 181 17 [1,3,16,0,14,12,10,0,7,0,9,15,0,5,6,2] [] Required := by
  refine splitGap ?_ step149788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149789⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149790⟩, True.intro⟩, step149791⟩, True.intro⟩, True.intro⟩, step149792⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149793 : Forces 17 181 18 [1,3,0,16,14,12,10,0,7,0,9,15,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step149794 : Forces 17 181 18 [1,3,17,16,14,12,10,0,7,0,9,15,0,5,6,2] [] Required := by
  refine collision 1 4 4 7 36 ?_
  decide +kernel

theorem step149795 : Forces 17 181 18 [1,3,0,16,14,12,10,17,7,0,9,15,0,5,6,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step149796 : Forces 17 181 18 [1,3,0,16,14,12,10,0,7,17,9,15,0,5,6,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step149797 : Forces 17 181 18 [1,3,0,16,14,12,10,0,7,0,9,15,17,5,6,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step119260 : Forces 17 181 17 [1,3,0,16,14,12,10,0,7,0,9,15,0,5,6,2] [] Required := by
  refine splitGap ?_ step149793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149794⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149795⟩, True.intro⟩, step149796⟩, True.intro⟩, True.intro⟩, step149797⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119261 : Forces 17 181 17 [1,3,0,0,14,12,10,16,7,0,9,15,0,5,6,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step149798 : Forces 17 181 18 [1,3,0,0,14,12,10,0,7,16,9,15,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step149799 : Forces 17 181 18 [1,3,17,0,14,12,10,0,7,16,9,15,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step170318 : Forces 17 181 19 [1,3,0,17,14,12,10,0,7,16,9,15,0,5,6,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step170319 : Forces 17 181 19 [1,3,18,17,14,12,10,0,7,16,9,15,0,5,6,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step170320 : Forces 17 181 19 [1,3,0,17,14,12,10,18,7,16,9,15,0,5,6,2] [] Required := by
  refine collision 5 8 9 12 40 ?_
  decide +kernel

theorem step170321 : Forces 17 181 19 [1,3,0,17,14,12,10,0,7,16,9,15,18,5,6,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step149800 : Forces 17 181 18 [1,3,0,17,14,12,10,0,7,16,9,15,0,5,6,2] [] Required := by
  refine splitGap ?_ step170318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170319⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170321⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149801 : Forces 17 181 18 [1,3,0,0,14,12,10,17,7,16,9,15,0,5,6,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step149802 : Forces 17 181 18 [1,3,0,0,14,12,10,0,7,16,9,15,17,5,6,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step119262 : Forces 17 181 17 [1,3,0,0,14,12,10,0,7,16,9,15,0,5,6,2] [] Required := by
  refine splitGap ?_ step149798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149799⟩, step149800⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149802⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119263 : Forces 17 181 17 [1,3,0,0,14,12,10,0,7,0,9,15,16,5,6,2] [] Required := by
  refine collision 4 7 11 14 36 ?_
  decide +kernel

theorem step94526 : Forces 17 181 16 [1,3,0,0,14,12,10,0,7,0,9,15,0,5,6,2] [] Required := by
  refine splitGap ?_ step119258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119259⟩, step119260⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119261⟩, True.intro⟩, step119262⟩, True.intro⟩, True.intro⟩, step119263⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94527 : Forces 17 181 16 [1,3,0,0,14,12,10,0,7,0,9,0,15,5,6,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step75389 : Forces 17 181 15 [1,3,0,0,14,12,10,0,7,0,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step94521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94522⟩, step94523⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94524⟩, True.intro⟩, step94525⟩, True.intro⟩, step94526⟩, step94527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75390 : Forces 17 181 15 [1,3,0,0,0,12,10,14,7,0,9,0,0,5,6,2] [] Required := by
  refine priced 10002 [(360,p 0x430a0c59b314918a40b51c528c4d134618830c2),(181,p 0x430a0c599314916a40b51c528c4cf2c518828c2),(180,p 0x10ba631664b52452903cd24418820c2),(270,p 0x10b6631664b52452903cb24418820c2),(90,p 0x85b318b2e5a923cb24418820c2),(270,p 0x1b64c62c52942c91c318818c2)] ?_
  decide +kernel

theorem step94528 : Forces 17 181 16 [1,3,0,0,0,12,10,0,7,14,9,0,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41c520c4cf34618830c2),(4,p 0x430a0c58d62863125cb41c520c44f34618830c2),(12,p 0x4309cc58d62863125ca41c4a0c44f34518828c2),(8,p 0x216cc62c631454941c420c3cb24418820c2),(4,p 0x6d9318b22420e3491c318818c2),(2,p 0x6cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step94529 : Forces 17 181 16 [1,3,15,0,0,12,10,0,7,14,9,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x3663182108162108)] ?_
  decide +kernel

theorem step119264 : Forces 17 181 17 [1,3,0,15,0,12,10,0,7,14,9,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step119265 : Forces 17 181 17 [1,3,16,15,0,12,10,0,7,14,9,0,0,5,6,2] [] Required := by
  refine priced 3 [(1,p 0x3ec98c59321071a2948)] ?_
  decide +kernel

theorem step149803 : Forces 17 181 18 [1,3,0,15,16,12,10,0,7,14,9,0,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step149804 : Forces 17 181 18 [1,3,17,15,16,12,10,0,7,14,9,0,0,5,6,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step149805 : Forces 17 181 18 [1,3,0,15,16,12,10,17,7,14,9,0,0,5,6,2] [] Required := by
  refine collision 4 7 7 10 38 ?_
  decide +kernel

theorem step170322 : Forces 17 181 19 [1,3,0,15,16,12,10,0,7,14,9,17,0,5,6,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step170323 : Forces 17 181 19 [1,3,18,15,16,12,10,0,7,14,9,17,0,5,6,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step170324 : Forces 17 181 19 [1,3,0,15,16,12,10,18,7,14,9,17,0,5,6,2] [] Required := by
  refine collision 5 8 9 12 40 ?_
  decide +kernel

theorem step170325 : Forces 17 181 19 [1,3,0,15,16,12,10,0,7,14,9,17,18,5,6,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step149806 : Forces 17 181 18 [1,3,0,15,16,12,10,0,7,14,9,17,0,5,6,2] [] Required := by
  refine splitGap ?_ step170322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170325⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149807 : Forces 17 181 18 [1,3,0,15,16,12,10,0,7,14,9,0,17,5,6,2] [] Required := by
  refine collision 8 11 12 16 30 ?_
  decide +kernel

theorem step119266 : Forces 17 181 17 [1,3,0,15,16,12,10,0,7,14,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step149803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149804⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149805⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149806⟩, step149807⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119267 : Forces 17 181 17 [1,3,0,15,0,12,10,16,7,14,9,0,0,5,6,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step149808 : Forces 17 181 18 [1,3,0,15,0,12,10,0,7,14,9,16,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step149809 : Forces 17 181 18 [1,3,17,15,0,12,10,0,7,14,9,16,0,5,6,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step149810 : Forces 17 181 18 [1,3,0,15,17,12,10,0,7,14,9,16,0,5,6,2] [] Required := by
  refine collision 4 7 9 12 39 ?_
  decide +kernel

theorem step149811 : Forces 17 181 18 [1,3,0,15,0,12,10,17,7,14,9,16,0,5,6,2] [] Required := by
  refine collision 5 8 9 12 39 ?_
  decide +kernel

theorem step149812 : Forces 17 181 18 [1,3,0,15,0,12,10,0,7,14,9,16,17,5,6,2] [] Required := by
  refine collision 8 11 12 16 30 ?_
  decide +kernel

theorem step119268 : Forces 17 181 17 [1,3,0,15,0,12,10,0,7,14,9,16,0,5,6,2] [] Required := by
  refine splitGap ?_ step149808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149809⟩, True.intro⟩, step149810⟩, True.intro⟩, True.intro⟩, step149811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149812⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119269 : Forces 17 181 17 [1,3,0,15,0,12,10,0,7,14,9,0,16,5,6,2] [] Required := by
  refine collision 8 10 12 14 21 ?_
  decide +kernel

theorem step94530 : Forces 17 181 16 [1,3,0,15,0,12,10,0,7,14,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step119264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119265⟩, True.intro⟩, step119266⟩, True.intro⟩, True.intro⟩, step119267⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119268⟩, step119269⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119270 : Forces 17 181 17 [1,3,0,0,15,12,10,0,7,14,9,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290612828f34618830c2),(4,p 0x2185062c6b1431892e5a0e290610828f34618830c2),(12,p 0x2184e62c6b1431892e520e250610828f34518828c2),(8,p 0x85b318b18c515250710830b24418820c2),(4,p 0x1b64c62c89083891c318818c2),(2,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step119271 : Forces 17 181 17 [1,3,16,0,15,12,10,0,7,14,9,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6084202108)] ?_
  decide +kernel

theorem step149813 : Forces 17 181 18 [1,3,0,16,15,12,10,0,7,14,9,0,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step149814 : Forces 17 181 18 [1,3,17,16,15,12,10,0,7,14,9,0,0,5,6,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step149815 : Forces 17 181 18 [1,3,0,16,15,12,10,17,7,14,9,0,0,5,6,2] [] Required := by
  refine collision 4 6 6 8 27 ?_
  decide +kernel

theorem step170326 : Forces 17 181 19 [1,3,0,16,15,12,10,0,7,14,9,17,0,5,6,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step170327 : Forces 17 181 19 [1,3,18,16,15,12,10,0,7,14,9,17,0,5,6,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step170328 : Forces 17 181 19 [1,3,0,16,15,12,10,18,7,14,9,17,0,5,6,2] [] Required := by
  refine collision 5 8 9 12 40 ?_
  decide +kernel

theorem step170329 : Forces 17 181 19 [1,3,0,16,15,12,10,0,7,14,9,17,18,5,6,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step149816 : Forces 17 181 18 [1,3,0,16,15,12,10,0,7,14,9,17,0,5,6,2] [] Required := by
  refine splitGap ?_ step170326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170328⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170329⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149817 : Forces 17 181 18 [1,3,0,16,15,12,10,0,7,14,9,0,17,5,6,2] [] Required := by
  refine collision 8 11 12 16 30 ?_
  decide +kernel

theorem step119272 : Forces 17 181 17 [1,3,0,16,15,12,10,0,7,14,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step149813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149814⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149815⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149816⟩, step149817⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119273 : Forces 17 181 17 [1,3,0,0,15,12,10,16,7,14,9,0,0,5,6,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step119274 : Forces 17 181 17 [1,3,0,0,15,12,10,0,7,14,9,16,0,5,6,2] [] Required := by
  refine priced 10003 [(513,p 0x10a0d6106ac835439a932620e2d061482913c718838c2),(769,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step119275 : Forces 17 181 17 [1,3,0,0,15,12,10,0,7,14,9,0,16,5,6,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step94531 : Forces 17 181 16 [1,3,0,0,15,12,10,0,7,14,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step119270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119271⟩, step119272⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119273⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119274⟩, step119275⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94532 : Forces 17 181 16 [1,3,0,0,0,12,10,15,7,14,9,0,0,5,6,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step94533 : Forces 17 181 16 [1,3,0,0,0,12,10,0,7,14,9,15,0,5,6,2] [] Required := by
  refine priced 9996 [(444,p 0x2141ac20d5906a8835264c41c5a0c5533c718838c2),(445,p 0xd6b44a102c91c318818c2),(667,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step94534 : Forces 17 181 16 [1,3,0,0,0,12,10,0,7,14,9,0,15,5,6,2] [] Required := by
  refine priced 9999 [(392,p 0x10a0c58e62863125cb41c520c4cf2c518828c2),(196,p 0x3663164c941c420c3cb1c318818c2),(1961,p 0x19318b22420e3491c318818c2),(980,p 0x162108)] ?_
  decide +kernel

theorem step75391 : Forces 17 181 15 [1,3,0,0,0,12,10,0,7,14,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step94528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94529⟩, step94530⟩, step94531⟩, True.intro⟩, True.intro⟩, step94532⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94533⟩, step94534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94535 : Forces 17 181 16 [1,3,0,0,0,12,10,0,7,0,9,14,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41c520c4cf34618830c2),(4,p 0x42835841ab3662925cb41c520c44f34618830c2),(12,p 0x42835839ab3662925ca41c4a0c44f34518828c2),(8,p 0x2135ac325a9254941c420c3cb24418820c2),(4,p 0x1ad697294922420e3491c318818c2),(2,p 0x1ad68a52842102c91c318818c2)] ?_
  decide +kernel

theorem step94536 : Forces 17 181 16 [1,3,15,0,0,12,10,0,7,0,9,14,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0xd6b452942108162108)] ?_
  decide +kernel

theorem step119276 : Forces 17 181 17 [1,3,0,15,0,12,10,0,7,0,9,14,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step119277 : Forces 17 181 17 [1,3,16,15,0,12,10,0,7,0,9,14,0,5,6,2] [] Required := by
  refine priced 10 [(1,p 0x10a0d60e6acc98a497290712830f1ca40a51852882942),(1,p 0x14a508420294a)] ?_
  decide +kernel

theorem step149818 : Forces 17 181 18 [1,3,0,15,16,12,10,0,7,0,9,14,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step170330 : Forces 17 181 19 [1,3,17,15,16,12,10,0,7,0,9,14,0,5,6,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a),(4,p 0x8506b083566cc524b96838a418420a),(12,p 0x8506b073566cc524b948389418420a),(8,p 0x2135ac325a9254941c420c),(4,p 0x1ad697294922420e),(2,p 0x1ad68a5284210)] ?_
  decide +kernel

theorem step170331 : Forces 17 181 19 [1,3,17,15,16,12,10,18,7,0,9,14,0,5,6,2] [] Required := by
  refine collision 1 4 6 9 35 ?_
  decide +kernel

theorem step170332 : Forces 17 181 19 [1,3,17,15,16,12,10,0,7,18,9,14,0,5,6,2] [] Required := by
  refine collision 2 5 8 12 48 ?_
  decide +kernel

theorem step170333 : Forces 17 181 19 [1,3,17,15,16,12,10,0,7,0,9,14,18,5,6,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step149819 : Forces 17 181 18 [1,3,17,15,16,12,10,0,7,0,9,14,0,5,6,2] [] Required := by
  refine splitGap ?_ step170330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170331⟩, True.intro⟩, step170332⟩, True.intro⟩, True.intro⟩, step170333⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149820 : Forces 17 181 18 [1,3,0,15,16,12,10,17,7,0,9,14,0,5,6,2] [] Required := by
  refine priced 9997 [(588,p 0x2141ac20d59b314918a40b51c528c34618830c2),(196,p 0x10a0d6106acc98a48b520528e2c518828c2),(589,p 0xa52818c6)] ?_
  decide +kernel

theorem step170334 : Forces 17 181 19 [1,3,0,15,16,12,10,0,7,17,9,14,0,5,6,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step170335 : Forces 17 181 19 [1,3,18,15,16,12,10,0,7,17,9,14,0,5,6,2] [] Required := by
  refine collision 2 4 8 11 33 ?_
  decide +kernel

theorem step170336 : Forces 17 181 19 [1,3,0,15,16,12,10,18,7,17,9,14,0,5,6,2] [] Required := by
  refine collision 5 8 9 12 40 ?_
  decide +kernel

theorem step170337 : Forces 17 181 19 [1,3,0,15,16,12,10,0,7,17,9,14,18,5,6,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step149821 : Forces 17 181 18 [1,3,0,15,16,12,10,0,7,17,9,14,0,5,6,2] [] Required := by
  refine splitGap ?_ step170334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170335⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170337⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149822 : Forces 17 181 18 [1,3,0,15,16,12,10,0,7,0,9,14,17,5,6,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step119278 : Forces 17 181 17 [1,3,0,15,16,12,10,0,7,0,9,14,0,5,6,2] [] Required := by
  refine splitGap ?_ step149818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149819⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149820⟩, True.intro⟩, step149821⟩, True.intro⟩, True.intro⟩, step149822⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119279 : Forces 17 181 17 [1,3,0,15,0,12,10,16,7,0,9,14,0,5,6,2] [] Required := by
  refine collision 7 9 10 12 23 ?_
  decide +kernel

theorem step119280 : Forces 17 181 17 [1,3,0,15,0,12,10,0,7,16,9,14,0,5,6,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step119281 : Forces 17 181 17 [1,3,0,15,0,12,10,0,7,0,9,14,16,5,6,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step94537 : Forces 17 181 16 [1,3,0,15,0,12,10,0,7,0,9,14,0,5,6,2] [] Required := by
  refine splitGap ?_ step119276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119277⟩, True.intro⟩, step119278⟩, True.intro⟩, True.intro⟩, step119279⟩, True.intro⟩, step119280⟩, True.intro⟩, True.intro⟩, step119281⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119282 : Forces 17 181 17 [1,3,0,0,15,12,10,0,7,0,9,14,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(4,p 0x2141ac20d59b31492e5a0e290610828f34618830c2),(12,p 0x2141ac1cd59b31492e520e250610828f34518828c2),(8,p 0x84d6b0c96a495250710830b24418820c2),(4,p 0x6b5a5ca52489083891c318818c2),(2,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step149823 : Forces 17 181 18 [1,3,16,0,15,12,10,0,7,0,9,14,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a4992d0714830941478c41862083102),(4,p 0x10a0d6106acd98a4972d0714830841478c41862083102),(12,p 0x10a0d60e6acd98a497290712830841478c41852082902),(8,p 0x426b5864b524a92838841858841842082102),(4,p 0x35ad2e529244841c2108),(2,p 0x35ad14a5084202108)] ?_
  decide +kernel

theorem step149824 : Forces 17 181 18 [1,3,16,17,15,12,10,0,7,0,9,14,0,5,6,2] [] Required := by
  refine collision 0 4 4 7 37 ?_
  decide +kernel

theorem step149825 : Forces 17 181 18 [1,3,16,0,15,12,10,17,7,0,9,14,0,5,6,2] [] Required := by
  refine collision 4 6 6 8 27 ?_
  decide +kernel

theorem step149826 : Forces 17 181 18 [1,3,16,0,15,12,10,0,7,17,9,14,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step149827 : Forces 17 181 18 [1,3,16,0,15,12,10,0,7,0,9,14,17,5,6,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step119283 : Forces 17 181 17 [1,3,16,0,15,12,10,0,7,0,9,14,0,5,6,2] [] Required := by
  refine splitGap ?_ step149823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149824⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149825⟩, True.intro⟩, step149826⟩, True.intro⟩, True.intro⟩, step149827⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149828 : Forces 17 181 18 [1,3,0,16,15,12,10,0,7,0,9,14,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step149829 : Forces 17 181 18 [1,3,17,16,15,12,10,0,7,0,9,14,0,5,6,2] [] Required := by
  refine collision 0 4 4 7 37 ?_
  decide +kernel

theorem step149830 : Forces 17 181 18 [1,3,0,16,15,12,10,17,7,0,9,14,0,5,6,2] [] Required := by
  refine collision 4 6 6 8 27 ?_
  decide +kernel

theorem step170338 : Forces 17 181 19 [1,3,0,16,15,12,10,0,7,17,9,14,0,5,6,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step170339 : Forces 17 181 19 [1,3,18,16,15,12,10,0,7,17,9,14,0,5,6,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step170340 : Forces 17 181 19 [1,3,0,16,15,12,10,18,7,17,9,14,0,5,6,2] [] Required := by
  refine collision 5 8 9 12 40 ?_
  decide +kernel

theorem step170341 : Forces 17 181 19 [1,3,0,16,15,12,10,0,7,17,9,14,18,5,6,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step149831 : Forces 17 181 18 [1,3,0,16,15,12,10,0,7,17,9,14,0,5,6,2] [] Required := by
  refine splitGap ?_ step170338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170340⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170341⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149832 : Forces 17 181 18 [1,3,0,16,15,12,10,0,7,0,9,14,17,5,6,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step119284 : Forces 17 181 17 [1,3,0,16,15,12,10,0,7,0,9,14,0,5,6,2] [] Required := by
  refine splitGap ?_ step149828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149830⟩, True.intro⟩, step149831⟩, True.intro⟩, True.intro⟩, step149832⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119285 : Forces 17 181 17 [1,3,0,0,15,12,10,16,7,0,9,14,0,5,6,2] [] Required := by
  refine collision 7 9 10 12 23 ?_
  decide +kernel

theorem step119286 : Forces 17 181 17 [1,3,0,0,15,12,10,0,7,16,9,14,0,5,6,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step119287 : Forces 17 181 17 [1,3,0,0,15,12,10,0,7,0,9,14,16,5,6,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step94538 : Forces 17 181 16 [1,3,0,0,15,12,10,0,7,0,9,14,0,5,6,2] [] Required := by
  refine splitGap ?_ step119282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119283⟩, step119284⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119285⟩, True.intro⟩, step119286⟩, True.intro⟩, True.intro⟩, step119287⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94539 : Forces 17 181 16 [1,3,0,0,0,12,10,15,7,0,9,14,0,5,6,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step94540 : Forces 17 181 16 [1,3,0,0,0,12,10,0,7,15,9,14,0,5,6,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step94541 : Forces 17 181 16 [1,3,0,0,0,12,10,0,7,0,9,14,15,5,6,2] [] Required := by
  refine priced 282 [(4,p 0x36629264b41c520c4cf34618830c2),(4,p 0x3662925cb41c520c44f34618830c2),(12,p 0x3662925ca41c4a0c44f34518828c2),(8,p 0x325a9254941c420c3cb24418820c2),(4,p 0x17294922420e3491c318818c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step75392 : Forces 17 181 15 [1,3,0,0,0,12,10,0,7,0,9,14,0,5,6,2] [] Required := by
  refine splitGap ?_ step94535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94536⟩, step94537⟩, step94538⟩, True.intro⟩, True.intro⟩, step94539⟩, True.intro⟩, step94540⟩, True.intro⟩, True.intro⟩, step94541⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75393 : Forces 17 181 15 [1,3,0,0,0,12,10,0,7,0,9,0,14,5,6,2] [] Required := by
  refine priced 10004 [(556,p 0x21418b3262925ca41c4a0c4cf2c518828c2),(555,p 0x1d318b2e5a924c941c420c3cb24418820c2),(556,p 0xc98c597294922420e3491c318818c2)] ?_
  decide +kernel

theorem step58567 : Forces 17 181 14 [1,3,0,0,0,12,10,0,7,0,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step75386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75387⟩, step75388⟩, step75389⟩, True.intro⟩, True.intro⟩, step75390⟩, True.intro⟩, step75391⟩, True.intro⟩, step75392⟩, step75393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35059 : Forces 17 181 13 [1,3,0,0,0,12,10,0,7,0,9,0,0,5,6,2] [] Required := by
  refine advance 13 16 ?_ step58567
  decide +kernel

theorem step35060 : Forces 17 181 13 [1,3,0,0,0,0,10,12,7,0,9,0,0,5,6,2] [] Required := by
  refine priced 10000 [(113,p 0x861418b366292314816a3954d134618830c2),(113,p 0x861418b366292314816a3954cf34618830c2),(113,p 0x861418b3262922d4816a3934cf34618830c2),(339,p 0x8613d8b3262922d4816a39344f2c518828c2),(339,p 0x42d98c5992d4914a4113cb24418820c2),(113,p 0x1b64c62cb94a48f3491c318818c2),(169,p 0x1b318c14a50d2c91c318818c2)] ?_
  decide +kernel

theorem step35061 : Forces 17 181 13 [1,3,0,0,0,0,10,0,7,12,9,0,0,5,6,2] [] Required := by
  refine priced 101 [(2,p 0x861418b20c510624c9883975533c718838c2),(3,p 0x861398b18c50c624b9483933cf2c518828c2),(4,p 0x42d98c58c628a92838f3cb24418820c2),(2,p 0x1d64c62c990838f34b24318818c2),(3,p 0x1d64c62c990838f34b1c318818c2),(1,p 0x1b318c10840f2c91c318818c2),(2,p 0x6962108)] ?_
  decide +kernel

theorem step35062 : Forces 17 181 13 [1,3,0,0,0,0,10,0,7,0,9,12,0,5,6,2] [] Required := by
  refine priced 9999 [(952,p 0x8506b0735664c524b94839344f2c518828c2),(477,p 0x1ad697294910840f2c91c318818c2),(476,p 0x318c)] ?_
  decide +kernel

theorem step35063 : Forces 17 181 13 [1,3,0,0,0,0,10,0,7,0,9,0,12,5,6,2] [] Required := by
  refine priced 10001 [(148,p 0x42831684c524c9683954cf34618830c2),(51,p 0x4283166cc524b96839544f34618830c2),(100,p 0x427b1664c524b96839344f34518828c2),(244,p 0x42731664c524b94839344f34518828c2),(99,p 0x42731664c524b94839344f2c518828c2),(300,p 0x3a631664b524a9283913cd24418820c2),(191,p 0x3263165ca524990838f34b24318818c2),(4,p 0x3263165ca524990838f34b1c318818c2),(4,p 0x3263165ca524890838f34b1c318818c2),(144,p 0x3263165ca524890838f3491c318818c2),(78,p 0x6318294a10840d2c91c318818c2),(27,p 0xc630529421081a59218c6)] ?_
  decide +kernel

theorem step17454 : Forces 17 181 12 [1,3,0,0,0,0,10,0,7,0,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step35055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35056⟩, step35057⟩, step35058⟩, step35059⟩, True.intro⟩, step35060⟩, True.intro⟩, step35061⟩, True.intro⟩, step35062⟩, step35063⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7093 : Forces 17 181 11 [1,3,0,0,0,0,10,0,7,0,9,0,0,5,6,2] [] Required := by
  refine advance 13 15 ?_ step17454
  decide +kernel

theorem step7094 : Forces 17 181 11 [1,3,0,0,0,0,0,10,7,0,9,0,0,5,6,2] [] Required := by
  refine priced 10001 [(519,p 0x10c283166cc52462905d54cf34618830c2),(185,p 0x10c2731664c5245a905d344d2c518828c2),(19,p 0x10c273165cb52452904d344d2c418820c2),(37,p 0x10ba63165cb52452904d33cb24418820c2),(167,p 0x10b263165cb52452904cf34b24418820c2),(37,p 0x859318b2e52924cf34b24418820c2),(176,p 0x6cc63052943cd2c91c318818c2)] ?_
  decide +kernel

theorem step7095 : Forces 17 181 11 [1,3,0,0,0,0,0,0,7,10,9,0,0,5,6,2] [] Required := by
  refine priced 10001 [(195,p 0x10c28316418a1cc4995d54cf34618830c2),(159,p 0x10c28316358a18c4995d54cf34618830c2),(177,p 0x10c27316318a18c4975533cd2c518828c2),(177,p 0x85b318b18c5154d13cb24418820c2),(88,p 0x42c98c59344f34b24318818c2),(620,p 0x3ac98c59344f34b24318818c2),(88,p 0x3ac98c59344f34b1c318818c2),(531,p 0x1e6962108)] ?_
  decide +kernel

theorem step7096 : Forces 17 181 11 [1,3,0,0,0,0,0,0,7,0,9,10,0,5,6,2] [] Required := by
  refine priced 10000 [(513,p 0x10a0d6106acd98a4995d54cf34618830c2),(256,p 0x10a0d6106acc98a4975533cf2c518828c2),(257,p 0xd6b4b94a4913cd2c91c318818c2),(256,p 0x14a5113cd2c91c318818c2),(256,p 0x3c63182108)] ?_
  decide +kernel

theorem step7097 : Forces 17 181 11 [1,3,0,0,0,0,0,0,7,0,9,0,10,5,6,2] [] Required := by
  refine priced 10000 [(2,p 0x85062d098a49965755344718838c2),(46,p 0x85062d098a4996554d13c618830c2),(2,p 0x85062cf98a4995d54d13c618830c2),(78,p 0x85062cd98a4975d544f34618830c2),(321,p 0x85062cc98a49755344f34518828c2),(379,p 0x7cc62cc96a4954d13cd2c418820c2),(81,p 0x6cc62cc96a4954d13cb24418820c2),(308,p 0x64c62cb96a49544f3cb1c318818c2),(14,p 0x318c14a51144f3491c318818c2),(43,p 0x318c14a5113cd2c91c318818c2),(740,p 0x6318294a2279a59218c6),(224,p 0xc630529444f18c61218c6)] ?_
  decide +kernel

theorem step2984 : Forces 17 181 10 [1,3,0,0,0,0,0,0,7,0,0,9,0,5,6,2] [] Required := by
  refine priced 99 [(2,p 0x2141ac42e98a4995d54cf34618830c2),(4,p 0x2141ac3ac98a49755344f2c518828c2),(2,p 0x2141ac3ac98a4975533cf2c518828c2),(1,p 0x2141ac3ac98a4975533cd2c518828c2),(1,p 0x35ad32a94a4913cf3491c318818c2),(1,p 0x32a94a4913cf2c91c318818c2),(1,p 0x2ea94a4913cf2c91c318818c2),(1,p 0x2ea94a4913cd2c91c318818c2)] ?_
  decide +kernel

theorem step2985 : Forces 17 181 10 [1,3,0,0,0,0,0,0,7,0,0,0,9,5,6,2] [] Required := by
  refine priced 10003 [(142,p 0x10c2e9aa4995d54cf34618830c2),(142,p 0x10c2e9aa4975d54cf34618830c2),(142,p 0x10c2d98a4975d54cf34618830c2),(283,p 0x10b6c96a4975533cd2c518828c2),(284,p 0xeb2b96a4954cf3cd24418820c2),(142,p 0xcb2b94a49144f3491c318818c2),(71,p 0x32b94a5113cd2c91c318818c2)] ?_
  decide +kernel

theorem step2986 : Forces 17 181 10 [1,3,0,0,0,0,0,0,0,7,0,0,0,5,6,2] [9] Required := by
  refine priced 282 [(4,p 0x430c26ad46595d54cf34618830c2),(4,p 0x430c26ad46575d544f34618830c2),(12,p 0x430ba6ad465755344f34518828c2),(8,p 0x42db262d45d54d13cb24418820c2),(4,p 0x36cb25ad455144f3491c318818c2),(2,p 0xdb25ad64d13cd2c91c318818c2)] ?_
  decide +kernel

theorem step2987 : Forces 17 181 10 [1,3,9,0,0,0,0,0,0,7,0,0,0,5,6,2] [] Required := by
  refine collision 0 3 13 16 13 ?_
  decide +kernel

end Pure17L181
