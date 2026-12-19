import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step88482 : Forces 17 181 15 [1,3,0,0,0,0,8,0,10,12,9,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c9683954cf34618830c2),(4,p 0x861418b1ac50c624b96839544f34618830c2),(12,p 0x861398b1ac50c624b94839344f34518828c2),(8,p 0x42d98c58c628a9283913cb24418820c2),(4,p 0x1b64c62c890838f3491c318818c2),(2,p 0x1b318c10840d2c91c318818c2)] ?_
  decide +kernel

theorem step88483 : Forces 17 181 15 [1,3,14,0,0,0,8,0,10,12,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6084206962108)] ?_
  decide +kernel

theorem step109738 : Forces 17 181 16 [1,3,0,14,0,0,8,0,10,12,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41caa6394834618830c2),(4,p 0x430a0c58d62863125cb41caa2394834618830c2),(12,p 0x4309cc58d62863125ca41c9a2394834518828c2),(8,p 0x216cc62c631454941c89e294824418820c2),(4,p 0x36c98c59121071e314a1c318818c2),(2,p 0x36631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step109739 : Forces 17 181 16 [1,3,15,14,0,0,8,0,10,12,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36631821081a294a)] ?_
  decide +kernel

theorem step138569 : Forces 17 181 17 [1,3,0,14,15,0,8,0,10,12,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step138570 : Forces 17 181 17 [1,3,16,14,15,0,8,0,10,12,9,0,0,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x42c98c59325071e398a)] ?_
  decide +kernel

theorem step138571 : Forces 17 181 17 [1,3,0,14,15,16,8,0,10,12,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 11 31 ?_
  decide +kernel

theorem step138572 : Forces 17 181 17 [1,3,0,14,15,0,8,16,10,12,9,0,0,6,5,2] [] Required := by
  refine priced 25 [(2,p 0x4309cc58c62863124c831439882c518828c2),(1,p 0x216cc62c631444731431882c418820c2),(1,p 0xc630318c)] ?_
  decide +kernel

theorem step162455 : Forces 17 181 18 [1,3,0,14,15,0,8,0,10,12,9,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e549314398834618830c2),(4,p 0x8506b0835635aa2e5a0e548314398834618830c2),(12,p 0x8506b0735635aa2e520e4c8314398834518828c2),(8,p 0x109ad615250722398a24418820c2),(4,p 0x1ad69121071e318a1c318818c2),(2,p 0x1ad688420318c1c318818c2)] ?_
  decide +kernel

theorem step162456 : Forces 17 181 18 [1,3,17,14,15,0,8,0,10,12,9,16,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step162457 : Forces 17 181 18 [1,3,0,14,15,17,8,0,10,12,9,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step162458 : Forces 17 181 18 [1,3,0,14,15,0,8,17,10,12,9,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step162459 : Forces 17 181 18 [1,3,0,14,15,0,8,0,10,12,9,16,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e549314398834618830c2),(4,p 0x2e5a0e548314398834618830c2),(12,p 0x2e520e4c8314398834518828c2),(8,p 0x15250722398a24418820c2),(4,p 0x1121071e318a1c318818c2),(2,p 0x8420318c1c318818c2)] ?_
  decide +kernel

theorem step138573 : Forces 17 181 17 [1,3,0,14,15,0,8,0,10,12,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step162455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162456⟩, True.intro⟩, True.intro⟩, step162457⟩, True.intro⟩, step162458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138574 : Forces 17 181 17 [1,3,0,14,15,0,8,0,10,12,9,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step109740 : Forces 17 181 16 [1,3,0,14,15,0,8,0,10,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138570⟩, True.intro⟩, True.intro⟩, step138571⟩, True.intro⟩, step138572⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138573⟩, step138574⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138575 : Forces 17 181 17 [1,3,0,14,0,15,8,0,10,12,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step138576 : Forces 17 181 17 [1,3,16,14,0,15,8,0,10,12,9,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x10b66316318a2a4a0e21061e2948),(1,p 0x42c98c59321071a2948)] ?_
  decide +kernel

theorem step138577 : Forces 17 181 17 [1,3,0,14,16,15,8,0,10,12,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 11 31 ?_
  decide +kernel

theorem step138578 : Forces 17 181 17 [1,3,0,14,0,15,8,16,10,12,9,0,0,6,5,2] [] Required := by
  refine priced 10001 [(667,p 0x2184e62c631431892239482c518828c2),(666,p 0x10b66316318a1e294824418820c2),(667,p 0xc630294a)] ?_
  decide +kernel

theorem step162460 : Forces 17 181 18 [1,3,0,14,0,15,8,0,10,12,9,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step162461 : Forces 17 181 18 [1,3,17,14,0,15,8,0,10,12,9,16,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step162462 : Forces 17 181 18 [1,3,0,14,17,15,8,0,10,12,9,16,0,6,5,2] [] Required := by
  refine collision 3 5 8 11 31 ?_
  decide +kernel

theorem step162463 : Forces 17 181 18 [1,3,0,14,0,15,8,17,10,12,9,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step162464 : Forces 17 181 18 [1,3,0,14,0,15,8,0,10,12,9,16,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step138579 : Forces 17 181 17 [1,3,0,14,0,15,8,0,10,12,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step162460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162461⟩, True.intro⟩, step162462⟩, True.intro⟩, True.intro⟩, step162463⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162464⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138580 : Forces 17 181 17 [1,3,0,14,0,15,8,0,10,12,9,0,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step109741 : Forces 17 181 16 [1,3,0,14,0,15,8,0,10,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138576⟩, True.intro⟩, step138577⟩, True.intro⟩, True.intro⟩, step138578⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138579⟩, step138580⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109742 : Forces 17 181 16 [1,3,0,14,0,0,8,15,10,12,9,0,0,6,5,2] [] Required := by
  refine priced 10002 [(476,p 0x861398b1ac50c6249a239482c518828c2),(953,p 0x42d98c58c62889e294824418820c2),(952,p 0x318c1a294a)] ?_
  decide +kernel

theorem step109743 : Forces 17 181 16 [1,3,0,14,0,0,8,0,10,12,9,15,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x10a0d60f6ac6b545cb41c9a239482c518828c2),(740,p 0x1ad69121071e294a1c318818c2),(371,p 0x6b5a21081e294a1c318818c2),(1111,p 0x1a294a)] ?_
  decide +kernel

theorem step109744 : Forces 17 181 16 [1,3,0,14,0,0,8,0,10,12,9,0,15,6,5,2] [] Required := by
  refine collision 9 11 12 14 21 ?_
  decide +kernel

theorem step88484 : Forces 17 181 15 [1,3,0,14,0,0,8,0,10,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109739⟩, True.intro⟩, step109740⟩, step109741⟩, True.intro⟩, step109742⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109743⟩, step109744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109745 : Forces 17 181 16 [1,3,0,0,14,0,8,0,10,12,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step109746 : Forces 17 181 16 [1,3,15,0,14,0,8,0,10,12,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step138581 : Forces 17 181 17 [1,3,0,15,14,0,8,0,10,12,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step138582 : Forces 17 181 17 [1,3,16,15,14,0,8,0,10,12,9,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 31 ?_
  decide +kernel

theorem step162465 : Forces 17 181 18 [1,3,0,15,14,16,8,0,10,12,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step162466 : Forces 17 181 18 [1,3,17,15,14,16,8,0,10,12,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step162467 : Forces 17 181 18 [1,3,0,15,14,16,8,17,10,12,9,0,0,6,5,2] [] Required := by
  refine priced 10000 [(667,p 0x4309cc58c62863122c518828c2),(666,p 0x216cc62c631424418820c2)] ?_
  decide +kernel

theorem step162468 : Forces 17 181 18 [1,3,0,15,14,16,8,0,10,12,9,17,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 38 ?_
  decide +kernel

theorem step162469 : Forces 17 181 18 [1,3,0,15,14,16,8,0,10,12,9,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step138583 : Forces 17 181 17 [1,3,0,15,14,16,8,0,10,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step162465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162467⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162468⟩, step162469⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138584 : Forces 17 181 17 [1,3,0,15,14,0,8,16,10,12,9,0,0,6,5,2] [] Required := by
  refine priced 25 [(2,p 0x4309cc58c62863124c831439882c518828c2),(1,p 0x216cc62c631444731431882c418820c2),(1,p 0xc630318c)] ?_
  decide +kernel

theorem step162470 : Forces 17 181 18 [1,3,0,15,14,0,8,0,10,12,9,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e549314398834618830c2),(4,p 0x8506b0835635aa2e5a0e548314398834618830c2),(12,p 0x8506b0735635aa2e520e4c8314398834518828c2),(8,p 0x109ad615250722398a24418820c2),(4,p 0x1ad69121071e318a1c318818c2),(2,p 0x1ad688420318c1c318818c2)] ?_
  decide +kernel

theorem step162471 : Forces 17 181 18 [1,3,17,15,14,0,8,0,10,12,9,16,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step162472 : Forces 17 181 18 [1,3,0,15,14,17,8,0,10,12,9,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step162473 : Forces 17 181 18 [1,3,0,15,14,0,8,17,10,12,9,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step162474 : Forces 17 181 18 [1,3,0,15,14,0,8,0,10,12,9,16,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e549314398834618830c2),(4,p 0x2e5a0e548314398834618830c2),(12,p 0x2e520e4c8314398834518828c2),(8,p 0x15250722398a24418820c2),(4,p 0x1121071e318a1c318818c2),(2,p 0x8420318c1c318818c2)] ?_
  decide +kernel

theorem step138585 : Forces 17 181 17 [1,3,0,15,14,0,8,0,10,12,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step162470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162471⟩, True.intro⟩, True.intro⟩, step162472⟩, True.intro⟩, step162473⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162474⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138586 : Forces 17 181 17 [1,3,0,15,14,0,8,0,10,12,9,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step109747 : Forces 17 181 16 [1,3,0,15,14,0,8,0,10,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138582⟩, True.intro⟩, True.intro⟩, step138583⟩, True.intro⟩, step138584⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138585⟩, step138586⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138587 : Forces 17 181 17 [1,3,0,0,14,15,8,0,10,12,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290612828f34618830c2),(4,p 0x2185062c6b1431892e5a0e290610828f34618830c2),(12,p 0x2184e62c6b1431892e520e250610828f34518828c2),(8,p 0x85b318b18c515250710830b24418820c2),(4,p 0x1b64c62c89083891c318818c2),(2,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step138588 : Forces 17 181 17 [1,3,16,0,14,15,8,0,10,12,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6084202108)] ?_
  decide +kernel

theorem step162475 : Forces 17 181 18 [1,3,0,16,14,15,8,0,10,12,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step162476 : Forces 17 181 18 [1,3,17,16,14,15,8,0,10,12,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step162477 : Forces 17 181 18 [1,3,0,16,14,15,8,17,10,12,9,0,0,6,5,2] [] Required := by
  refine priced 10000 [(667,p 0x4309cc58c62863122c518828c2),(666,p 0x216cc62c631424418820c2)] ?_
  decide +kernel

theorem step174020 : Forces 17 181 19 [1,3,0,16,14,15,8,0,10,12,9,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174021 : Forces 17 181 19 [1,3,18,16,14,15,8,0,10,12,9,17,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 38 ?_
  decide +kernel

theorem step174022 : Forces 17 181 19 [1,3,0,16,14,15,8,18,10,12,9,17,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step174023 : Forces 17 181 19 [1,3,0,16,14,15,8,0,10,12,9,17,18,6,5,2] [] Required := by
  refine collision 8 11 12 16 31 ?_
  decide +kernel

theorem step162478 : Forces 17 181 18 [1,3,0,16,14,15,8,0,10,12,9,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step174020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162479 : Forces 17 181 18 [1,3,0,16,14,15,8,0,10,12,9,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step138589 : Forces 17 181 17 [1,3,0,16,14,15,8,0,10,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step162475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162477⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162478⟩, step162479⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138590 : Forces 17 181 17 [1,3,0,0,14,15,8,16,10,12,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x10c27316318a18c48f2c518828c2),(834,p 0x3ac98c58b1c318818c2)] ?_
  decide +kernel

theorem step138591 : Forces 17 181 17 [1,3,0,0,14,15,8,0,10,12,9,16,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 37 ?_
  decide +kernel

theorem step138592 : Forces 17 181 17 [1,3,0,0,14,15,8,0,10,12,9,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step109748 : Forces 17 181 16 [1,3,0,0,14,15,8,0,10,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138588⟩, step138589⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138590⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138591⟩, step138592⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109749 : Forces 17 181 16 [1,3,0,0,14,0,8,15,10,12,9,0,0,6,5,2] [] Required := by
  refine priced 10000 [(111,p 0x2185062c8314358918c40c61cb9462913c718838c2),(667,p 0x861398b18c50c624990628f2c518828c2),(222,p 0x42d98c58c62888e628b24418820c2),(333,p 0x1b318c0e63091c318818c2)] ?_
  decide +kernel

theorem step109750 : Forces 17 181 16 [1,3,0,0,14,0,8,0,10,12,9,15,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x10a0d6106ac6b545cb41c990628f2c518828c2),(1333,p 0x1ad69121070e63091c318818c2),(1333,p 0x63182108)] ?_
  decide +kernel

theorem step109751 : Forces 17 181 16 [1,3,0,0,14,0,8,0,10,12,9,0,15,6,5,2] [] Required := by
  refine collision 9 11 12 14 21 ?_
  decide +kernel

theorem step88485 : Forces 17 181 15 [1,3,0,0,14,0,8,0,10,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109746⟩, step109747⟩, True.intro⟩, step109748⟩, True.intro⟩, step109749⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109750⟩, step109751⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88486 : Forces 17 181 15 [1,3,0,0,0,14,8,0,10,12,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step88487 : Forces 17 181 15 [1,3,0,0,0,0,8,14,10,12,9,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step88488 : Forces 17 181 15 [1,3,0,0,0,0,8,0,10,12,9,14,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x2141ac1cd58d6a8b96839344f2c518828c2),(834,p 0x35ad10840f2c91c318818c2),(833,p 0x6962108)] ?_
  decide +kernel

theorem step88489 : Forces 17 181 15 [1,3,0,0,0,0,8,0,10,12,9,0,14,6,5,2] [] Required := by
  refine priced 9999 [(256,p 0x21418b20c50d624c9683954cf2c518828c2),(513,p 0x6cc62ca92838f34b1c318818c2),(1795,p 0x64c62c890838f3491c318818c2),(257,p 0x318c10840d2c91c318818c2)] ?_
  decide +kernel

theorem step71439 : Forces 17 181 14 [1,3,0,0,0,0,8,0,10,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step88482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88483⟩, step88484⟩, step88485⟩, step88486⟩, True.intro⟩, step88487⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88488⟩, step88489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52781 : Forces 17 181 13 [1,3,0,0,0,0,8,0,10,12,9,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71439
  decide +kernel

theorem step52782 : Forces 17 181 13 [1,3,0,0,0,0,8,0,10,0,9,12,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x8506b083566cc524b96839344f2c518828c2),(1,p 0x8506b0835664c524b94839344f2c518828c2),(2,p 0x294a10840f2c91c318818c2),(1,p 0x529421081a59218c6),(1,p 0x14a5084206962108),(1,p 0xa5286962108)] ?_
  decide +kernel

theorem step52783 : Forces 17 181 13 [1,3,0,0,0,0,8,0,10,0,9,0,12,6,5,2] [] Required := by
  refine priced 10001 [(488,p 0x4283166cc524b96839344f2c518828c2),(488,p 0x3a63165cb52499283913cb24418820c2),(487,p 0x3663165ca524992838f3cb24318818c2),(244,p 0x6318294a10840d2c91c318818c2),(976,p 0xa5286962108)] ?_
  decide +kernel

theorem step52784 : Forces 17 181 13 [1,3,0,0,0,0,8,0,0,10,9,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c28316358a32c9683954cf34618830c2),(4,p 0x10c28316358a32b96839544f34618830c2),(12,p 0x10c27316358a32b94839344f34518828c2),(8,p 0x10b66316318a2ea9283913cb24418820c2),(4,p 0x6d9318b2a890838f3491c318818c2),(2,p 0x6cc630990840d2c91c318818c2)] ?_
  decide +kernel

theorem step52785 : Forces 17 181 13 [1,3,12,0,0,0,8,0,0,10,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663184c84206962108)] ?_
  decide +kernel

end Pure17L181
