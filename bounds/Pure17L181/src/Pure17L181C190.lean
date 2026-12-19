import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step75978 : Forces 17 181 15 [1,3,0,0,12,0,10,0,9,0,7,0,0,5,6,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41ca92628f34618830c2),(4,p 0x861418b3662925cb41ca90628f34618830c2),(12,p 0x861398b3662925ca41c990628f34518828c2),(8,p 0x85b318b325a9254941c88e628b24418820c2),(4,p 0x6d9318b2e529244841c78c62891c318818c2),(2,p 0x6cc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step75979 : Forces 17 181 15 [1,3,14,0,12,0,10,0,9,0,7,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x366318294a1084063182108)] ?_
  decide +kernel

theorem step95508 : Forces 17 181 16 [1,3,0,14,12,0,10,0,9,0,7,0,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e549314398834618830c2),(4,p 0x430a0c59b31492e5a0e548314398834618830c2),(12,p 0x4309cc59b31492e520e4c8314398834518828c2),(8,p 0x216cc62cc96a495250722398a24418820c2),(4,p 0x1b64c62cb94a49121071e318a1c318818c2),(2,p 0x1b318c14a508420318c1c318818c2)] ?_
  decide +kernel

theorem step95509 : Forces 17 181 16 [1,3,15,14,12,0,10,0,9,0,7,0,0,5,6,2] [] Required := by
  refine priced 10003 [(286,p 0x4309cc59931492a4a0e4473143988),(285,p 0x42e9ac5992d492a4a0e4473143188),(858,p 0x42e98c5992d492a4a0e4473143188),(1142,p 0x318c14a508420318c)] ?_
  decide +kernel

theorem step120353 : Forces 17 181 17 [1,3,0,14,12,15,10,0,9,0,7,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step120354 : Forces 17 181 17 [1,3,16,14,12,15,10,0,9,0,7,0,0,5,6,2] [] Required := by
  refine priced 10005 [(556,p 0x10c2831664c524b948389418420a),(833,p 0x42c98c5972d4926420e),(1667,p 0x18c60a5284210)] ?_
  decide +kernel

theorem step120355 : Forces 17 181 17 [1,3,0,14,12,15,10,16,9,0,7,0,0,5,6,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step120356 : Forces 17 181 17 [1,3,0,14,12,15,10,0,9,16,7,0,0,5,6,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step120357 : Forces 17 181 17 [1,3,0,14,12,15,10,0,9,0,7,16,0,5,6,2] [] Required := by
  refine priced 10001 [(455,p 0x8506b0835664c524b968389418420a34618830c2),(454,p 0x8506b0735664c524b948389418420a2c518828c2),(455,p 0x14a50842018c6)] ?_
  decide +kernel

theorem step120358 : Forces 17 181 17 [1,3,0,14,12,15,10,0,9,0,7,0,16,5,6,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step95510 : Forces 17 181 16 [1,3,0,14,12,15,10,0,9,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step120353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120354⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120355⟩, True.intro⟩, step120356⟩, True.intro⟩, step120357⟩, step120358⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95511 : Forces 17 181 16 [1,3,0,14,12,0,10,15,9,0,7,0,0,5,6,2] [] Required := by
  refine priced 10001 [(909,p 0x2184e62cc98a48b520528e4c831439882c518828c2),(455,p 0x3ac98c59729491e318a24318818c2)] ?_
  decide +kernel

theorem step120359 : Forces 17 181 17 [1,3,0,14,12,0,10,0,9,15,7,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step120360 : Forces 17 181 17 [1,3,16,14,12,0,10,0,9,15,7,0,0,5,6,2] [] Required := by
  refine priced 10003 [(1429,p 0x10ba6b16318a2a4a0e4473143188),(1428,p 0x18c608420318c)] ?_
  decide +kernel

theorem step120361 : Forces 17 181 17 [1,3,0,14,12,16,10,0,9,15,7,0,0,5,6,2] [] Required := by
  refine collision 3 5 5 7 26 ?_
  decide +kernel

theorem step120362 : Forces 17 181 17 [1,3,0,14,12,0,10,16,9,15,7,0,0,5,6,2] [] Required := by
  refine collision 3 5 6 8 26 ?_
  decide +kernel

theorem step120363 : Forces 17 181 17 [1,3,0,14,12,0,10,0,9,15,7,16,0,5,6,2] [] Required := by
  refine priced 10 [(1,p 0x42835839ab2e520e4c831439882c518828c2),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step120364 : Forces 17 181 17 [1,3,0,14,12,0,10,0,9,15,7,0,16,5,6,2] [] Required := by
  refine priced 10003 [(667,p 0x85062c6b1431892e5a0e4c831439882c518828c2),(666,p 0xc98c59321071e318a24418820c2)] ?_
  decide +kernel

theorem step95512 : Forces 17 181 16 [1,3,0,14,12,0,10,0,9,15,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step120359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120360⟩, True.intro⟩, True.intro⟩, step120361⟩, True.intro⟩, step120362⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120363⟩, step120364⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95513 : Forces 17 181 16 [1,3,0,14,12,0,10,0,9,0,7,15,0,5,6,2] [] Required := by
  refine priced 10 [(1,p 0x2141ac1cd59931492e520e4c831439882c518828c2),(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step95514 : Forces 17 181 16 [1,3,0,14,12,0,10,0,9,0,7,0,15,5,6,2] [] Required := by
  refine collision 3 5 12 15 26 ?_
  decide +kernel

theorem step75980 : Forces 17 181 15 [1,3,0,14,12,0,10,0,9,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step95508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95509⟩, True.intro⟩, True.intro⟩, step95510⟩, True.intro⟩, step95511⟩, True.intro⟩, step95512⟩, True.intro⟩, step95513⟩, step95514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95515 : Forces 17 181 16 [1,3,0,0,12,14,10,0,9,0,7,0,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290612828f34618830c2),(4,p 0x430a0c59b31492e5a0e290610828f34618830c2),(12,p 0x4309cc59b31492e520e250610828f34518828c2),(8,p 0x216cc62cc96a495250710830b24418820c2),(4,p 0xdb263165ca52489083891c318818c2),(2,p 0x366318294a1084091c318818c2)] ?_
  decide +kernel

theorem step95516 : Forces 17 181 16 [1,3,15,0,12,14,10,0,9,0,7,0,0,5,6,2] [] Required := by
  refine priced 9999 [(588,p 0x2185062cd98a4972d0712830841478c41862083102),(1177,p 0x759318b2e52924c841c2908)] ?_
  decide +kernel

theorem step120365 : Forces 17 181 17 [1,3,0,15,12,14,10,0,9,0,7,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step120366 : Forces 17 181 17 [1,3,16,15,12,14,10,0,9,0,7,0,0,5,6,2] [] Required := by
  refine priced 10005 [(556,p 0x10c2831664c524b948389418420a),(833,p 0x42c98c5972d4926420e),(1667,p 0x18c60a5284210)] ?_
  decide +kernel

theorem step120367 : Forces 17 181 17 [1,3,0,15,12,14,10,16,9,0,7,0,0,5,6,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step150487 : Forces 17 181 18 [1,3,0,15,12,14,10,0,9,16,7,0,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step150488 : Forces 17 181 18 [1,3,17,15,12,14,10,0,9,16,7,0,0,5,6,2] [] Required := by
  refine collision 2 4 8 11 32 ?_
  decide +kernel

theorem step150489 : Forces 17 181 18 [1,3,0,15,12,14,10,17,9,16,7,0,0,5,6,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step150490 : Forces 17 181 18 [1,3,0,15,12,14,10,0,9,16,7,17,0,5,6,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step150491 : Forces 17 181 18 [1,3,0,15,12,14,10,0,9,16,7,0,17,5,6,2] [] Required := by
  refine priced 3 [(1,p 0x19318b26420e1c318818c2)] ?_
  decide +kernel

theorem step120368 : Forces 17 181 17 [1,3,0,15,12,14,10,0,9,16,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step150487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150489⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150490⟩, step150491⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120369 : Forces 17 181 17 [1,3,0,15,12,14,10,0,9,0,7,16,0,5,6,2] [] Required := by
  refine priced 10001 [(455,p 0x8506b0835664c524b968389418420a34618830c2),(454,p 0x8506b0735664c524b948389418420a2c518828c2),(455,p 0x14a50842018c6)] ?_
  decide +kernel

theorem step120370 : Forces 17 181 17 [1,3,0,15,12,14,10,0,9,0,7,0,16,5,6,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step95517 : Forces 17 181 16 [1,3,0,15,12,14,10,0,9,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step120365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120367⟩, True.intro⟩, step120368⟩, True.intro⟩, step120369⟩, step120370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95518 : Forces 17 181 16 [1,3,0,0,12,14,10,15,9,0,7,0,0,5,6,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step95519 : Forces 17 181 16 [1,3,0,0,12,14,10,0,9,15,7,0,0,5,6,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step95520 : Forces 17 181 16 [1,3,0,0,12,14,10,0,9,0,7,15,0,5,6,2] [] Required := by
  refine priced 10003 [(741,p 0x2141ac20d59b3149325a0e250612828f34618830c2),(370,p 0x1ad69729491084091c318818c2)] ?_
  decide +kernel

theorem step95521 : Forces 17 181 16 [1,3,0,0,12,14,10,0,9,0,7,0,15,5,6,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step75981 : Forces 17 181 15 [1,3,0,0,12,14,10,0,9,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step95515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95516⟩, step95517⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95518⟩, True.intro⟩, step95519⟩, True.intro⟩, step95520⟩, step95521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75982 : Forces 17 181 15 [1,3,0,0,12,0,10,14,9,0,7,0,0,5,6,2] [] Required := by
  refine priced 9999 [(81,p 0x430a0c599314916a40b51c992628f34618830c2),(242,p 0x430a0c599314916a40b51c992628f34518828c2),(483,p 0x4309cc599314916a40b51c990628f2c518828c2),(54,p 0x10b263165cb52478e628b24418820c2),(538,p 0xeb263165ca52478c628b1c318818c2),(107,p 0x6318294a0c63091c318818c2)] ?_
  decide +kernel

theorem step95522 : Forces 17 181 16 [1,3,0,0,12,0,10,0,9,14,7,0,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step95523 : Forces 17 181 16 [1,3,15,0,12,0,10,0,9,14,7,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step120371 : Forces 17 181 17 [1,3,0,15,12,0,10,0,9,14,7,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step120372 : Forces 17 181 17 [1,3,16,15,12,0,10,0,9,14,7,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0xd98c608420318c)] ?_
  decide +kernel

theorem step150492 : Forces 17 181 18 [1,3,0,15,12,16,10,0,9,14,7,0,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step150493 : Forces 17 181 18 [1,3,17,15,12,16,10,0,9,14,7,0,0,5,6,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step150494 : Forces 17 181 18 [1,3,0,15,12,16,10,17,9,14,7,0,0,5,6,2] [] Required := by
  refine collision 5 7 7 9 26 ?_
  decide +kernel

theorem step150495 : Forces 17 181 18 [1,3,0,15,12,16,10,0,9,14,7,17,0,5,6,2] [] Required := by
  refine collision 4 7 9 12 38 ?_
  decide +kernel

theorem step150496 : Forces 17 181 18 [1,3,0,15,12,16,10,0,9,14,7,0,17,5,6,2] [] Required := by
  refine collision 8 11 12 16 30 ?_
  decide +kernel

theorem step120373 : Forces 17 181 17 [1,3,0,15,12,16,10,0,9,14,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step150492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150494⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150495⟩, step150496⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120374 : Forces 17 181 17 [1,3,0,15,12,0,10,16,9,14,7,0,0,5,6,2] [] Required := by
  refine priced 9999 [(833,p 0x4309cc58c62863124c831439882c518828c2),(834,p 0x759318b1e318a1c318818c2)] ?_
  decide +kernel

theorem step120375 : Forces 17 181 17 [1,3,0,15,12,0,10,0,9,14,7,16,0,5,6,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step120376 : Forces 17 181 17 [1,3,0,15,12,0,10,0,9,14,7,0,16,5,6,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step95524 : Forces 17 181 16 [1,3,0,15,12,0,10,0,9,14,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step120371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120372⟩, True.intro⟩, True.intro⟩, step120373⟩, True.intro⟩, step120374⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120375⟩, step120376⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95525 : Forces 17 181 16 [1,3,0,0,12,15,10,0,9,14,7,0,0,5,6,2] [] Required := by
  refine priced 9997 [(526,p 0x2185062c6b1431892e5a0e250610828f34518828c2),(1316,p 0x1d64c62c990838b1c318818c2),(263,p 0x759318b1084091c318818c2)] ?_
  decide +kernel

theorem step95526 : Forces 17 181 16 [1,3,0,0,12,0,10,15,9,14,7,0,0,5,6,2] [] Required := by
  refine priced 10003 [(667,p 0x861398b1ac50c624990628f2c518828c2),(1333,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step95527 : Forces 17 181 16 [1,3,0,0,12,0,10,0,9,14,7,15,0,5,6,2] [] Required := by
  refine priced 10003 [(323,p 0x2141ac20d5906a8735264c41cb9262913c718838c2),(322,p 0x10a0d6106ac6b545cb41c990628f2c518828c2),(645,p 0x21080c63091c318818c2),(323,p 0x421018c61218c6)] ?_
  decide +kernel

theorem step95528 : Forces 17 181 16 [1,3,0,0,12,0,10,0,9,14,7,0,15,5,6,2] [] Required := by
  refine priced 9999 [(476,p 0x10a0c58d62863125cb41c990628f2c518828c2),(953,p 0x3263164c841c78c628b1c318818c2),(952,p 0x32631644841c78c62891c318818c2)] ?_
  decide +kernel

theorem step75983 : Forces 17 181 15 [1,3,0,0,12,0,10,0,9,14,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step95522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95523⟩, step95524⟩, True.intro⟩, step95525⟩, True.intro⟩, step95526⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95527⟩, step95528⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75984 : Forces 17 181 15 [1,3,0,0,12,0,10,0,9,0,7,14,0,5,6,2] [] Required := by
  refine priced 9999 [(256,p 0x42835841ab3a629264b41ca92628f3c618830c2),(257,p 0x42835841ab36629264b41c992628f34618830c2),(128,p 0x42835841ab3662925cb41c990628f34518828c2),(128,p 0x4283583dab3262925ca41c990628f2c518828c2),(385,p 0x5a9421080c63091c318818c2)] ?_
  decide +kernel

theorem step75985 : Forces 17 181 15 [1,3,0,0,12,0,10,0,9,0,7,0,14,5,6,2] [] Required := by
  refine priced 10000 [(270,p 0x21418b3662925cb41c992628f34618830c2),(541,p 0x213d8b325a925ca41c990628f2c518828c2),(270,p 0x19318b2e52924c841c78c628b24318818c2),(270,p 0x19318b2e529244841c78c62891c318818c2)] ?_
  decide +kernel

theorem step58641 : Forces 17 181 14 [1,3,0,0,12,0,10,0,9,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step75978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75979⟩, step75980⟩, True.intro⟩, step75981⟩, True.intro⟩, step75982⟩, True.intro⟩, step75983⟩, True.intro⟩, step75984⟩, step75985⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35418 : Forces 17 181 13 [1,3,0,0,12,0,10,0,9,0,7,0,0,5,6,2] [] Required := by
  refine advance 13 16 ?_ step58641
  decide +kernel

theorem step75986 : Forces 17 181 15 [1,3,0,0,0,12,10,0,9,0,7,0,0,5,6,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41c520c4cf34618830c2),(4,p 0x861418b3662925cb41c520c44f34618830c2),(12,p 0x861398b3662925ca41c4a0c44f34518828c2),(8,p 0x85b318b325a9254941c420c3cb24418820c2),(4,p 0x36c98c597294922420e3491c318818c2),(2,p 0xd98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step75987 : Forces 17 181 15 [1,3,14,0,0,12,10,0,9,0,7,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x6cc63052942108162108)] ?_
  decide +kernel

theorem step95529 : Forces 17 181 16 [1,3,0,14,0,12,10,0,9,0,7,0,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step95530 : Forces 17 181 16 [1,3,15,14,0,12,10,0,9,0,7,0,0,5,6,2] [] Required := by
  refine priced 10001 [(357,p 0x2185062cd98a49729071283111ca40c51862883142),(1072,p 0x216cc62cb96a49321071a2948),(2142,p 0x318c14a508420294a)] ?_
  decide +kernel

theorem step120377 : Forces 17 181 17 [1,3,0,14,15,12,10,0,9,0,7,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step120378 : Forces 17 181 17 [1,3,16,14,15,12,10,0,9,0,7,0,0,5,6,2] [] Required := by
  refine priced 10005 [(556,p 0x10c2831664c524b948389418420a),(833,p 0x42c98c5972d4926420e),(1667,p 0x18c60a5284210)] ?_
  decide +kernel

theorem step120379 : Forces 17 181 17 [1,3,0,14,15,12,10,16,9,0,7,0,0,5,6,2] [] Required := by
  refine priced 10004 [(667,p 0x430a0c59b314918a40b51c528c34618830c2),(333,p 0x859318b2e5a9224418820c2)] ?_
  decide +kernel

theorem step150497 : Forces 17 181 18 [1,3,0,14,15,12,10,0,9,16,7,0,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step150498 : Forces 17 181 18 [1,3,17,14,15,12,10,0,9,16,7,0,0,5,6,2] [] Required := by
  refine priced 10000 [(1667,p 0x859318b26420e),(1666,p 0x759318b26420e)] ?_
  decide +kernel

theorem step150499 : Forces 17 181 18 [1,3,0,14,15,12,10,17,9,16,7,0,0,5,6,2] [] Required := by
  refine collision 4 6 6 8 27 ?_
  decide +kernel

theorem step170555 : Forces 17 181 19 [1,3,0,14,15,12,10,0,9,16,7,17,0,5,6,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step170556 : Forces 17 181 19 [1,3,18,14,15,12,10,0,9,16,7,17,0,5,6,2] [] Required := by
  refine collision 2 4 8 11 32 ?_
  decide +kernel

theorem step170557 : Forces 17 181 19 [1,3,0,14,15,12,10,18,9,16,7,17,0,5,6,2] [] Required := by
  refine collision 5 8 9 12 40 ?_
  decide +kernel

theorem step170558 : Forces 17 181 19 [1,3,0,14,15,12,10,0,9,16,7,17,18,5,6,2] [] Required := by
  refine collision 3 5 12 15 29 ?_
  decide +kernel

theorem step150500 : Forces 17 181 18 [1,3,0,14,15,12,10,0,9,16,7,17,0,5,6,2] [] Required := by
  refine splitGap ?_ step170555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170556⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170558⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150501 : Forces 17 181 18 [1,3,0,14,15,12,10,0,9,16,7,0,17,5,6,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step120380 : Forces 17 181 17 [1,3,0,14,15,12,10,0,9,16,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step150497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150498⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150499⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150500⟩, step150501⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150502 : Forces 17 181 18 [1,3,0,14,15,12,10,0,9,0,7,16,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step150503 : Forces 17 181 18 [1,3,17,14,15,12,10,0,9,0,7,16,0,5,6,2] [] Required := by
  refine priced 9996 [(833,p 0x8506b0835664c524b9683894184a0a),(834,p 0x5294)] ?_
  decide +kernel

theorem step150504 : Forces 17 181 18 [1,3,0,14,15,12,10,17,9,0,7,16,0,5,6,2] [] Required := by
  refine collision 4 6 6 8 27 ?_
  decide +kernel

theorem step170559 : Forces 17 181 19 [1,3,0,14,15,12,10,0,9,17,7,16,0,5,6,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step170560 : Forces 17 181 19 [1,3,18,14,15,12,10,0,9,17,7,16,0,5,6,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step170561 : Forces 17 181 19 [1,3,0,14,15,12,10,18,9,17,7,16,0,5,6,2] [] Required := by
  refine collision 5 8 9 12 40 ?_
  decide +kernel

theorem step170562 : Forces 17 181 19 [1,3,0,14,15,12,10,0,9,17,7,16,18,5,6,2] [] Required := by
  refine collision 3 5 12 15 29 ?_
  decide +kernel

theorem step150505 : Forces 17 181 18 [1,3,0,14,15,12,10,0,9,17,7,16,0,5,6,2] [] Required := by
  refine splitGap ?_ step170559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170561⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150506 : Forces 17 181 18 [1,3,0,14,15,12,10,0,9,0,7,16,17,5,6,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step120381 : Forces 17 181 17 [1,3,0,14,15,12,10,0,9,0,7,16,0,5,6,2] [] Required := by
  refine splitGap ?_ step150502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150504⟩, True.intro⟩, step150505⟩, True.intro⟩, True.intro⟩, step150506⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120382 : Forces 17 181 17 [1,3,0,14,15,12,10,0,9,0,7,0,16,5,6,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step95531 : Forces 17 181 16 [1,3,0,14,15,12,10,0,9,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step120377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120378⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120379⟩, True.intro⟩, step120380⟩, True.intro⟩, step120381⟩, step120382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120383 : Forces 17 181 17 [1,3,0,14,0,12,10,15,9,0,7,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e294626394834618830c2),(4,p 0x2185062cd98a48b5205a8e294622394834618830c2),(12,p 0x10c273166cc5245a90294722394834518828c2),(8,p 0x85b318b325a9229481e294824418820c2),(4,p 0xdb263165ca524314a1c318818c2),(2,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step120384 : Forces 17 181 17 [1,3,16,14,0,12,10,15,9,0,7,0,0,5,6,2] [] Required := by
  refine collision 0 4 6 9 34 ?_
  decide +kernel

theorem step120385 : Forces 17 181 17 [1,3,0,14,16,12,10,15,9,0,7,0,0,5,6,2] [] Required := by
  refine priced 10004 [(667,p 0x430a0c59b314918a40b51c528c34618830c2),(333,p 0x859318b2e5a9224418820c2)] ?_
  decide +kernel

theorem step120386 : Forces 17 181 17 [1,3,0,14,0,12,10,15,9,16,7,0,0,5,6,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step150507 : Forces 17 181 18 [1,3,0,14,0,12,10,15,9,0,7,16,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step150508 : Forces 17 181 18 [1,3,17,14,0,12,10,15,9,0,7,16,0,5,6,2] [] Required := by
  refine collision 1 4 6 9 34 ?_
  decide +kernel

theorem step150509 : Forces 17 181 18 [1,3,0,14,17,12,10,15,9,0,7,16,0,5,6,2] [] Required := by
  refine priced 9997 [(588,p 0x2141ac20d59b314918a40b51c528c34618830c2),(196,p 0x10a0d6106acc98a48b520528e2c518828c2),(589,p 0xa52818c6)] ?_
  decide +kernel

theorem step150510 : Forces 17 181 18 [1,3,0,14,0,12,10,15,9,17,7,16,0,5,6,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step150511 : Forces 17 181 18 [1,3,0,14,0,12,10,15,9,0,7,16,17,5,6,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step120387 : Forces 17 181 17 [1,3,0,14,0,12,10,15,9,0,7,16,0,5,6,2] [] Required := by
  refine splitGap ?_ step150507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150508⟩, True.intro⟩, step150509⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150510⟩, True.intro⟩, True.intro⟩, step150511⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120388 : Forces 17 181 17 [1,3,0,14,0,12,10,15,9,0,7,0,16,5,6,2] [] Required := by
  refine priced 10003 [(667,p 0x42831664b5245a9029472239482c518828c2),(1333,p 0x3263165ca524314a1c318818c2)] ?_
  decide +kernel

theorem step95532 : Forces 17 181 16 [1,3,0,14,0,12,10,15,9,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step120383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120384⟩, True.intro⟩, step120385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120386⟩, True.intro⟩, step120387⟩, step120388⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95533 : Forces 17 181 16 [1,3,0,14,0,12,10,0,9,15,7,0,0,5,6,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step95534 : Forces 17 181 16 [1,3,0,14,0,12,10,0,9,0,7,15,0,5,6,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step95535 : Forces 17 181 16 [1,3,0,14,0,12,10,0,9,0,7,0,15,5,6,2] [] Required := by
  refine priced 42 [(3,p 0x10a0c59931492e520e250622394834518828c2),(2,p 0xd98c5972d49264a0e21061e294824418820c2)] ?_
  decide +kernel

theorem step75988 : Forces 17 181 15 [1,3,0,14,0,12,10,0,9,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step95529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95530⟩, True.intro⟩, step95531⟩, True.intro⟩, True.intro⟩, step95532⟩, True.intro⟩, step95533⟩, True.intro⟩, step95534⟩, step95535⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95536 : Forces 17 181 16 [1,3,0,0,14,12,10,0,9,0,7,0,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290612828f34618830c2),(4,p 0x430a0c59b31492e5a0e290610828f34618830c2),(12,p 0x4309cc59b31492e520e250610828f34518828c2),(8,p 0x216cc62cc96a495250710830b24418820c2),(4,p 0xdb263165ca52489083891c318818c2),(2,p 0x366318294a1084091c318818c2)] ?_
  decide +kernel

theorem step95537 : Forces 17 181 16 [1,3,15,0,14,12,10,0,9,0,7,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a5084202108)] ?_
  decide +kernel

theorem step120389 : Forces 17 181 17 [1,3,0,15,14,12,10,0,9,0,7,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step120390 : Forces 17 181 17 [1,3,16,15,14,12,10,0,9,0,7,0,0,5,6,2] [] Required := by
  refine priced 10005 [(556,p 0x10c2831664c524b948389418420a),(833,p 0x42c98c5972d4926420e),(1667,p 0x18c60a5284210)] ?_
  decide +kernel

theorem step120391 : Forces 17 181 17 [1,3,0,15,14,12,10,16,9,0,7,0,0,5,6,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step150512 : Forces 17 181 18 [1,3,0,15,14,12,10,0,9,16,7,0,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step150513 : Forces 17 181 18 [1,3,17,15,14,12,10,0,9,16,7,0,0,5,6,2] [] Required := by
  refine collision 2 4 8 11 32 ?_
  decide +kernel

theorem step150514 : Forces 17 181 18 [1,3,0,15,14,12,10,17,9,16,7,0,0,5,6,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step170563 : Forces 17 181 19 [1,3,0,15,14,12,10,0,9,16,7,17,0,5,6,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step170564 : Forces 17 181 19 [1,3,18,15,14,12,10,0,9,16,7,17,0,5,6,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step170565 : Forces 17 181 19 [1,3,0,15,14,12,10,18,9,16,7,17,0,5,6,2] [] Required := by
  refine collision 5 8 9 12 40 ?_
  decide +kernel

theorem step170566 : Forces 17 181 19 [1,3,0,15,14,12,10,0,9,16,7,17,18,5,6,2] [] Required := by
  refine collision 3 5 12 15 29 ?_
  decide +kernel

theorem step150515 : Forces 17 181 18 [1,3,0,15,14,12,10,0,9,16,7,17,0,5,6,2] [] Required := by
  refine splitGap ?_ step170563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170565⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170566⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150516 : Forces 17 181 18 [1,3,0,15,14,12,10,0,9,16,7,0,17,5,6,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step120392 : Forces 17 181 17 [1,3,0,15,14,12,10,0,9,16,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step150512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150514⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150515⟩, step150516⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150517 : Forces 17 181 18 [1,3,0,15,14,12,10,0,9,0,7,16,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step150518 : Forces 17 181 18 [1,3,17,15,14,12,10,0,9,0,7,16,0,5,6,2] [] Required := by
  refine collision 0 4 4 7 36 ?_
  decide +kernel

theorem step150519 : Forces 17 181 18 [1,3,0,15,14,12,10,17,9,0,7,16,0,5,6,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step150520 : Forces 17 181 18 [1,3,0,15,14,12,10,0,9,17,7,16,0,5,6,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step150521 : Forces 17 181 18 [1,3,0,15,14,12,10,0,9,0,7,16,17,5,6,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step120393 : Forces 17 181 17 [1,3,0,15,14,12,10,0,9,0,7,16,0,5,6,2] [] Required := by
  refine splitGap ?_ step150517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150519⟩, True.intro⟩, step150520⟩, True.intro⟩, True.intro⟩, step150521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120394 : Forces 17 181 17 [1,3,0,15,14,12,10,0,9,0,7,0,16,5,6,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step95538 : Forces 17 181 16 [1,3,0,15,14,12,10,0,9,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step120389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120390⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120391⟩, True.intro⟩, step120392⟩, True.intro⟩, step120393⟩, step120394⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95539 : Forces 17 181 16 [1,3,0,0,14,12,10,15,9,0,7,0,0,5,6,2] [] Required := by
  refine priced 10003 [(667,p 0x10c283166cc5245a902d4714a30f34618830c2),(666,p 0x1d64c62cb94a48b1c318818c2)] ?_
  decide +kernel

theorem step95540 : Forces 17 181 16 [1,3,0,0,14,12,10,0,9,15,7,0,0,5,6,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step95541 : Forces 17 181 16 [1,3,0,0,14,12,10,0,9,0,7,15,0,5,6,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step95542 : Forces 17 181 16 [1,3,0,0,14,12,10,0,9,0,7,0,15,5,6,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step75989 : Forces 17 181 15 [1,3,0,0,14,12,10,0,9,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step95536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95537⟩, step95538⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95539⟩, True.intro⟩, step95540⟩, True.intro⟩, step95541⟩, step95542⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75990 : Forces 17 181 15 [1,3,0,0,0,12,10,14,9,0,7,0,0,5,6,2] [] Required := by
  refine priced 10000 [(347,p 0x430a0c59b314918a40b51c528c4d134618830c2),(278,p 0x2185062cc98a48b5205a8e44f2c518828c2),(208,p 0x10b6631664b52452903cb24418820c2),(209,p 0x859318b2e5a923cb24418820c2),(69,p 0x6d9318b2e52923491c318818c2),(208,p 0x1b64c62c5a942c91c318818c2)] ?_
  decide +kernel

theorem step95543 : Forces 17 181 16 [1,3,0,0,0,12,10,0,9,14,7,0,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41c520c4cf34618830c2),(4,p 0x430a0c58d62863125cb41c520c44f34618830c2),(12,p 0x4309cc58d62863125ca41c4a0c44f34518828c2),(8,p 0x216cc62c631454941c420c3cb24418820c2),(4,p 0x6d9318b22420e3491c318818c2),(2,p 0x6cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step95544 : Forces 17 181 16 [1,3,15,0,0,12,10,0,9,14,7,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x3663182108162108)] ?_
  decide +kernel

theorem step120395 : Forces 17 181 17 [1,3,0,15,0,12,10,0,9,14,7,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step120396 : Forces 17 181 17 [1,3,16,15,0,12,10,0,9,14,7,0,0,5,6,2] [] Required := by
  refine priced 5 [(1,p 0x42c98c59321071a2948),(1,p 0xdb2631644841c314a)] ?_
  decide +kernel

theorem step150522 : Forces 17 181 18 [1,3,0,15,16,12,10,0,9,14,7,0,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step150523 : Forces 17 181 18 [1,3,17,15,16,12,10,0,9,14,7,0,0,5,6,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step150524 : Forces 17 181 18 [1,3,0,15,16,12,10,17,9,14,7,0,0,5,6,2] [] Required := by
  refine priced 9996 [(333,p 0x10c28316418a1cc48c620630e3c718838c2),(667,p 0x216cc62c631424418820c2),(333,p 0xeb263161c318818c2)] ?_
  decide +kernel

theorem step150525 : Forces 17 181 18 [1,3,0,15,16,12,10,0,9,14,7,17,0,5,6,2] [] Required := by
  refine collision 4 7 9 12 38 ?_
  decide +kernel

theorem step150526 : Forces 17 181 18 [1,3,0,15,16,12,10,0,9,14,7,0,17,5,6,2] [] Required := by
  refine collision 8 11 12 16 30 ?_
  decide +kernel

theorem step120397 : Forces 17 181 17 [1,3,0,15,16,12,10,0,9,14,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step150522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150524⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150525⟩, step150526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120398 : Forces 17 181 17 [1,3,0,15,0,12,10,16,9,14,7,0,0,5,6,2] [] Required := by
  refine priced 82 [(2,p 0x861418b20c50d624631031872641483c718838c2),(1,p 0x2185062c6b14318922394834518828c2),(7,p 0x10b66316318a1e314824418820c2)] ?_
  decide +kernel

theorem step120399 : Forces 17 181 17 [1,3,0,15,0,12,10,0,9,14,7,16,0,5,6,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step120400 : Forces 17 181 17 [1,3,0,15,0,12,10,0,9,14,7,0,16,5,6,2] [] Required := by
  refine collision 9 11 12 14 21 ?_
  decide +kernel

theorem step95545 : Forces 17 181 16 [1,3,0,15,0,12,10,0,9,14,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step120395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120396⟩, True.intro⟩, step120397⟩, True.intro⟩, True.intro⟩, step120398⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120399⟩, step120400⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95546 : Forces 17 181 16 [1,3,0,0,15,12,10,0,9,14,7,0,0,5,6,2] [] Required := by
  refine priced 10005 [(417,p 0x2185062c83143989325a0e2d061282913c718838c2),(208,p 0x2164c62c992838b24418820c2),(833,p 0x1d64c62c990838b1c318818c2)] ?_
  decide +kernel

theorem step95547 : Forces 17 181 16 [1,3,0,0,0,12,10,15,9,14,7,0,0,5,6,2] [] Required := by
  refine priced 10004 [(556,p 0x861418b1ac50c62463104cf34618830c2),(555,p 0x216cc62c63143cb24418820c2)] ?_
  decide +kernel

theorem step95548 : Forces 17 181 16 [1,3,0,0,0,12,10,0,9,14,7,15,0,5,6,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step95549 : Forces 17 181 16 [1,3,0,0,0,12,10,0,9,14,7,0,15,5,6,2] [] Required := by
  refine priced 10000 [(148,p 0x10a0c590628631264b41c520c4cf34618830c2),(51,p 0x10a0c58d62863125cb41c520c44f34618830c2),(100,p 0x109ec58c62863125cb41c4a0c44f34518828c2),(244,p 0x109cc58c62863125ca41c4a0c44f34518828c2),(99,p 0x109cc58c62863125ca41c4a0c44f2c518828c2),(300,p 0x74c62c631454941c420c3cd24418820c2),(191,p 0x19318b26420e34b24318818c2),(4,p 0x19318b26420e34b1c318818c2),(4,p 0x19318b22420e34b1c318818c2),(144,p 0x19318b22420e3491c318818c2),(78,p 0xc63042102c91c318818c2),(27,p 0x18c60842059218c6)] ?_
  decide +kernel

theorem step75991 : Forces 17 181 15 [1,3,0,0,0,12,10,0,9,14,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step95543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95544⟩, step95545⟩, step95546⟩, True.intro⟩, True.intro⟩, step95547⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95548⟩, step95549⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95550 : Forces 17 181 16 [1,3,0,0,0,12,10,0,9,0,7,14,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41c520c4cf34618830c2),(4,p 0x42835841ab3662925cb41c520c44f34618830c2),(12,p 0x42835839ab3662925ca41c4a0c44f34518828c2),(8,p 0x2135ac325a9254941c420c3cb24418820c2),(4,p 0x1ad697294922420e3491c318818c2),(2,p 0x1ad68a52842102c91c318818c2)] ?_
  decide +kernel

theorem step95551 : Forces 17 181 16 [1,3,15,0,0,12,10,0,9,0,7,14,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0xd6b452942108162108)] ?_
  decide +kernel

theorem step120401 : Forces 17 181 17 [1,3,0,15,0,12,10,0,9,0,7,14,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step120402 : Forces 17 181 17 [1,3,16,15,0,12,10,0,9,0,7,14,0,5,6,2] [] Required := by
  refine priced 10 [(1,p 0x10a0d60e6acc98a497290712830f1ca40a51852882942),(1,p 0x14a508420294a)] ?_
  decide +kernel

theorem step150527 : Forces 17 181 18 [1,3,0,15,16,12,10,0,9,0,7,14,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step150528 : Forces 17 181 18 [1,3,17,15,16,12,10,0,9,0,7,14,0,5,6,2] [] Required := by
  refine collision 0 3 10 12 21 ?_
  decide +kernel

theorem step150529 : Forces 17 181 18 [1,3,0,15,16,12,10,17,9,0,7,14,0,5,6,2] [] Required := by
  refine priced 9997 [(588,p 0x2141ac20d59b314918a40b51c528c34618830c2),(196,p 0x10a0d6106acc98a48b520528e2c518828c2),(589,p 0xa52818c6)] ?_
  decide +kernel

theorem step150530 : Forces 17 181 18 [1,3,0,15,16,12,10,0,9,17,7,14,0,5,6,2] [] Required := by
  refine collision 4 7 9 12 38 ?_
  decide +kernel

theorem step150531 : Forces 17 181 18 [1,3,0,15,16,12,10,0,9,0,7,14,17,5,6,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step120403 : Forces 17 181 17 [1,3,0,15,16,12,10,0,9,0,7,14,0,5,6,2] [] Required := by
  refine splitGap ?_ step150527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150529⟩, True.intro⟩, step150530⟩, True.intro⟩, True.intro⟩, step150531⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120404 : Forces 17 181 17 [1,3,0,15,0,12,10,16,9,0,7,14,0,5,6,2] [] Required := by
  refine priced 10000 [(437,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(328,p 0x8506b0835664c5245a9029472239482c518828c2),(383,p 0x6b5a5ca524294a1c318818c2),(218,p 0xa528294a1c318818c2)] ?_
  decide +kernel

theorem step120405 : Forces 17 181 17 [1,3,0,15,0,12,10,0,9,16,7,14,0,5,6,2] [] Required := by
  refine priced 10003 [(513,p 0x10a0d6106ac835439a932620e2d062641483c718838c2),(256,p 0x6b5a4c841c294a1c318818c2),(513,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step120406 : Forces 17 181 17 [1,3,0,15,0,12,10,0,9,0,7,14,16,5,6,2] [] Required := by
  refine collision 10 12 12 14 21 ?_
  decide +kernel

theorem step95552 : Forces 17 181 16 [1,3,0,15,0,12,10,0,9,0,7,14,0,5,6,2] [] Required := by
  refine splitGap ?_ step120401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120402⟩, True.intro⟩, step120403⟩, True.intro⟩, True.intro⟩, step120404⟩, True.intro⟩, step120405⟩, True.intro⟩, True.intro⟩, step120406⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95553 : Forces 17 181 16 [1,3,0,0,15,12,10,0,9,0,7,14,0,5,6,2] [] Required := by
  refine priced 9999 [(233,p 0x2141ac20d59d3149325a0e290612828f34618830c2),(232,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(310,p 0x2141ac20d59931492e520e250610828f34518828c2),(388,p 0x2d4a1084091c318818c2),(155,p 0x294a1218c6)] ?_
  decide +kernel

theorem step95554 : Forces 17 181 16 [1,3,0,0,0,12,10,15,9,0,7,14,0,5,6,2] [] Required := by
  refine priced 9999 [(476,p 0x2141ac20d59b314918a40b51c528c4cf34618830c2),(238,p 0x10a0d6106acd98a48b5205a8e44f2c518828c2),(238,p 0x35ad2e52923491c318818c2),(477,p 0xd6b452942c91c318818c2)] ?_
  decide +kernel

theorem step95555 : Forces 17 181 16 [1,3,0,0,0,12,10,0,9,15,7,14,0,5,6,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step95556 : Forces 17 181 16 [1,3,0,0,0,12,10,0,9,0,7,14,15,5,6,2] [] Required := by
  refine priced 282 [(4,p 0x36629264b41c520c4cf34618830c2),(4,p 0x3662925cb41c520c44f34618830c2),(12,p 0x3662925ca41c4a0c44f34518828c2),(8,p 0x325a9254941c420c3cb24418820c2),(4,p 0x17294922420e3491c318818c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step75992 : Forces 17 181 15 [1,3,0,0,0,12,10,0,9,0,7,14,0,5,6,2] [] Required := by
  refine splitGap ?_ step95550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95551⟩, step95552⟩, step95553⟩, True.intro⟩, True.intro⟩, step95554⟩, True.intro⟩, step95555⟩, True.intro⟩, True.intro⟩, step95556⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75993 : Forces 17 181 15 [1,3,0,0,0,12,10,0,9,0,7,0,14,5,6,2] [] Required := by
  refine priced 10004 [(556,p 0x21418b3262925ca41c4a0c4cf2c518828c2),(555,p 0x1d318b2e5a924c941c420c3cb24418820c2),(556,p 0xc98c597294922420e3491c318818c2)] ?_
  decide +kernel

theorem step58642 : Forces 17 181 14 [1,3,0,0,0,12,10,0,9,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step75986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75987⟩, step75988⟩, step75989⟩, True.intro⟩, True.intro⟩, step75990⟩, True.intro⟩, step75991⟩, True.intro⟩, step75992⟩, step75993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35419 : Forces 17 181 13 [1,3,0,0,0,12,10,0,9,0,7,0,0,5,6,2] [] Required := by
  refine advance 13 16 ?_ step58642
  decide +kernel

theorem step35420 : Forces 17 181 13 [1,3,0,0,0,0,10,12,9,0,7,0,0,5,6,2] [] Required := by
  refine priced 10000 [(113,p 0x861418b366292314816a3954d134618830c2),(113,p 0x861418b366292314816a3954cf34618830c2),(113,p 0x861418b3262922d4816a3934cf34618830c2),(339,p 0x8613d8b3262922d4816a39344f2c518828c2),(339,p 0x42d98c5992d4914a4113cb24418820c2),(113,p 0x1b64c62cb94a48f3491c318818c2),(169,p 0x1b318c14a50d2c91c318818c2)] ?_
  decide +kernel

theorem step35421 : Forces 17 181 13 [1,3,0,0,0,0,10,0,9,12,7,0,0,5,6,2] [] Required := by
  refine priced 9998 [(190,p 0x861418b20c50e624c9883974d13c718838c2),(286,p 0x861418b1ac50c624b96839344f2c518828c2),(95,p 0x42d98c58c628a9283913cb24418820c2),(96,p 0x42d98c58c628a92838f3cb24418820c2),(95,p 0x2164c62c990838f34b24318818c2),(762,p 0x1d64c62c990838f34b24318818c2),(381,p 0x6962108)] ?_
  decide +kernel

theorem step35422 : Forces 17 181 13 [1,3,0,0,0,0,10,0,9,0,7,12,0,5,6,2] [] Required := by
  refine priced 9999 [(147,p 0x8506b0835684e524c9883974d13c718838c2),(147,p 0x8506b083566cc524c9683954cf34618830c2),(147,p 0x8506b083566cc524b96839344f34518828c2),(147,p 0x8506b0835664c524b96839344f34518828c2),(147,p 0x8506b0835664c524b96839344f2c518828c2),(589,p 0x294a10840d2c91c318818c2),(294,p 0x63182108)] ?_
  decide +kernel

theorem step35423 : Forces 17 181 13 [1,3,0,0,0,0,10,0,9,0,7,0,12,5,6,2] [] Required := by
  refine priced 10001 [(148,p 0x42831684c524c9683954cf34618830c2),(51,p 0x4283166cc524b96839544f34618830c2),(100,p 0x427b1664c524b96839344f34518828c2),(244,p 0x42731664c524b94839344f34518828c2),(99,p 0x42731664c524b94839344f2c518828c2),(300,p 0x3a631664b524a9283913cd24418820c2),(191,p 0x3263165ca524990838f34b24318818c2),(4,p 0x3263165ca524990838f34b1c318818c2),(4,p 0x3263165ca524890838f34b1c318818c2),(144,p 0x3263165ca524890838f3491c318818c2),(78,p 0x6318294a10840d2c91c318818c2),(27,p 0xc630529421081a59218c6)] ?_
  decide +kernel

theorem step7234 : Forces 17 181 11 [1,3,0,0,0,0,0,10,9,0,7,0,0,5,6,2] [] Required := by
  refine priced 10004 [(23,p 0x10c283166cc52462905d54d134618830c2),(506,p 0x10c283166cc52462905d54cf34618830c2),(23,p 0x10c2831664c5245a905d34cf34618830c2),(124,p 0x10c27b1664c5245a905d344d2c518828c2),(79,p 0x10b6631664b52452904d13cb24418820c2),(45,p 0x10b663165cb52452904d134b24418820c2),(135,p 0x10b263165cb52452904cf34b24418820c2),(45,p 0x859318b2e52924cf34b24418820c2),(146,p 0x6cc63052943cd2c91c318818c2),(23,p 0x3c63182108)] ?_
  decide +kernel

theorem step7235 : Forces 17 181 11 [1,3,0,0,0,0,0,0,9,10,7,0,0,5,6,2] [] Required := by
  refine priced 10001 [(195,p 0x10c28316418a1cc4995d54cf34618830c2),(159,p 0x10c28316358a18c4995d54cf34618830c2),(177,p 0x10c27316318a18c4975533cd2c518828c2),(177,p 0x85b318b18c5154d13cb24418820c2),(88,p 0x42c98c59344f34b24318818c2),(620,p 0x3ac98c59344f34b24318818c2),(88,p 0x3ac98c59344f34b1c318818c2),(531,p 0x1e6962108)] ?_
  decide +kernel

theorem step7236 : Forces 17 181 11 [1,3,0,0,0,0,0,0,9,0,7,10,0,5,6,2] [] Required := by
  refine priced 10000 [(513,p 0x10a0d6106acd98a4995d54cf34618830c2),(256,p 0x10a0d6106acc98a4975533cf2c518828c2),(257,p 0xd6b4b94a4913cd2c91c318818c2),(256,p 0x14a5113cd2c91c318818c2),(256,p 0x3c63182108)] ?_
  decide +kernel

theorem step7237 : Forces 17 181 11 [1,3,0,0,0,0,0,0,9,0,7,0,10,5,6,2] [] Required := by
  refine priced 10000 [(2,p 0x85062d098a49965755344718838c2),(46,p 0x85062d098a4996554d13c618830c2),(2,p 0x85062cf98a4995d54d13c618830c2),(78,p 0x85062cd98a4975d544f34618830c2),(321,p 0x85062cc98a49755344f34518828c2),(379,p 0x7cc62cc96a4954d13cd2c418820c2),(81,p 0x6cc62cc96a4954d13cb24418820c2),(308,p 0x64c62cb96a49544f3cb1c318818c2),(14,p 0x318c14a51144f3491c318818c2),(43,p 0x318c14a5113cd2c91c318818c2),(740,p 0x6318294a2279a59218c6),(224,p 0xc630529444f18c61218c6)] ?_
  decide +kernel

end Pure17L181
