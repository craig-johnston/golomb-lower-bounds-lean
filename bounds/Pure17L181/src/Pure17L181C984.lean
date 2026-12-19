import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step88514 : Forces 17 181 15 [1,3,0,0,0,0,8,0,12,10,9,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c9683954cf34618830c2),(4,p 0x861418b1ac50c624b96839544f34618830c2),(12,p 0x861398b1ac50c624b94839344f34518828c2),(8,p 0x42d98c58c628a9283913cb24418820c2),(4,p 0x1b64c62c890838f3491c318818c2),(2,p 0x1b318c10840d2c91c318818c2)] ?_
  decide +kernel

theorem step88515 : Forces 17 181 15 [1,3,14,0,0,0,8,0,12,10,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6084206962108)] ?_
  decide +kernel

theorem step109815 : Forces 17 181 16 [1,3,0,14,0,0,8,0,12,10,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41caa6394834618830c2),(4,p 0x430a0c58d62863125cb41caa2394834618830c2),(12,p 0x4309cc58d62863125ca41c9a2394834518828c2),(8,p 0x216cc62c631454941c89e294824418820c2),(4,p 0x36c98c59121071e314a1c318818c2),(2,p 0x36631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step109816 : Forces 17 181 16 [1,3,15,14,0,0,8,0,12,10,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step138731 : Forces 17 181 17 [1,3,0,14,15,0,8,0,12,10,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step138732 : Forces 17 181 17 [1,3,16,14,15,0,8,0,12,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step138733 : Forces 17 181 17 [1,3,0,14,15,16,8,0,12,10,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 11 31 ?_
  decide +kernel

theorem step138734 : Forces 17 181 17 [1,3,0,14,15,0,8,16,12,10,9,0,0,6,5,2] [] Required := by
  refine priced 10002 [(476,p 0x4309cc58d62863124c831439882c518828c2),(953,p 0x10b66316318a22398a24418820c2),(952,p 0xc630318c)] ?_
  decide +kernel

theorem step162630 : Forces 17 181 18 [1,3,0,14,15,0,8,0,12,10,9,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e549314398834618830c2),(4,p 0x8506b0835635aa2e5a0e548314398834618830c2),(12,p 0x8506b0735635aa2e520e4c8314398834518828c2),(8,p 0x109ad615250722398a24418820c2),(4,p 0x1ad69121071e318a1c318818c2),(2,p 0x1ad688420318c1c318818c2)] ?_
  decide +kernel

theorem step162631 : Forces 17 181 18 [1,3,17,14,15,0,8,0,12,10,9,16,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 35 ?_
  decide +kernel

theorem step162632 : Forces 17 181 18 [1,3,0,14,15,17,8,0,12,10,9,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step162633 : Forces 17 181 18 [1,3,0,14,15,0,8,17,12,10,9,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step162634 : Forces 17 181 18 [1,3,0,14,15,0,8,0,12,10,9,16,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e549314398834618830c2),(4,p 0x2e5a0e548314398834618830c2),(12,p 0x2e520e4c8314398834518828c2),(8,p 0x15250722398a24418820c2),(4,p 0x1121071e318a1c318818c2),(2,p 0x8420318c1c318818c2)] ?_
  decide +kernel

theorem step138735 : Forces 17 181 17 [1,3,0,14,15,0,8,0,12,10,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step162630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162631⟩, True.intro⟩, True.intro⟩, step162632⟩, True.intro⟩, step162633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162634⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138736 : Forces 17 181 17 [1,3,0,14,15,0,8,0,12,10,9,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step109817 : Forces 17 181 16 [1,3,0,14,15,0,8,0,12,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138732⟩, True.intro⟩, True.intro⟩, step138733⟩, True.intro⟩, step138734⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138735⟩, step138736⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138737 : Forces 17 181 17 [1,3,0,14,0,15,8,0,12,10,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step138738 : Forces 17 181 17 [1,3,16,14,0,15,8,0,12,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step138739 : Forces 17 181 17 [1,3,0,14,16,15,8,0,12,10,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 11 31 ?_
  decide +kernel

theorem step138740 : Forces 17 181 17 [1,3,0,14,0,15,8,16,12,10,9,0,0,6,5,2] [] Required := by
  refine priced 10001 [(667,p 0x2184e62c631431892239482c518828c2),(666,p 0x10b66316318a1e294824418820c2),(667,p 0xc630294a)] ?_
  decide +kernel

theorem step138741 : Forces 17 181 17 [1,3,0,14,0,15,8,0,12,10,9,16,0,6,5,2] [] Required := by
  refine priced 5002 [(115,p 0x10a0d6106ac835439a932620e2d062a41483c718838c2),(115,p 0x10a0d6106ac835439a932620e2d062641483c718838c2),(115,p 0x2135ac2a4a0e21061e294824418820c2),(287,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step138742 : Forces 17 181 17 [1,3,0,14,0,15,8,0,12,10,9,0,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step109818 : Forces 17 181 16 [1,3,0,14,0,15,8,0,12,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138738⟩, True.intro⟩, step138739⟩, True.intro⟩, True.intro⟩, step138740⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138741⟩, step138742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109819 : Forces 17 181 16 [1,3,0,14,0,0,8,15,12,10,9,0,0,6,5,2] [] Required := by
  refine priced 10002 [(476,p 0x861398b1ac50c6249a239482c518828c2),(953,p 0x42d98c58c62889e294824418820c2),(952,p 0x318c1a294a)] ?_
  decide +kernel

theorem step109820 : Forces 17 181 16 [1,3,0,14,0,0,8,0,12,10,9,15,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x10a0d60f6ac6b545cb41c9a239482c518828c2),(740,p 0x1ad69121071e294a1c318818c2),(371,p 0x6b5a21081e294a1c318818c2),(1111,p 0x1a294a)] ?_
  decide +kernel

theorem step109821 : Forces 17 181 16 [1,3,0,14,0,0,8,0,12,10,9,0,15,6,5,2] [] Required := by
  refine priced 10002 [(400,p 0x10a0c58d62863125cb41c9a239482c518828c2),(800,p 0x74c62c631454941c89e314824418820c2),(267,p 0x3663164c841c79a294824418820c2),(800,p 0x1a294a)] ?_
  decide +kernel

theorem step88516 : Forces 17 181 15 [1,3,0,14,0,0,8,0,12,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109816⟩, True.intro⟩, step109817⟩, step109818⟩, True.intro⟩, step109819⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109820⟩, step109821⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109822 : Forces 17 181 16 [1,3,0,0,14,0,8,0,12,10,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step109823 : Forces 17 181 16 [1,3,15,0,14,0,8,0,12,10,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step138743 : Forces 17 181 17 [1,3,0,15,14,0,8,0,12,10,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step138744 : Forces 17 181 17 [1,3,16,15,14,0,8,0,12,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step162635 : Forces 17 181 18 [1,3,0,15,14,16,8,0,12,10,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step162636 : Forces 17 181 18 [1,3,17,15,14,16,8,0,12,10,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304210)] ?_
  decide +kernel

theorem step162637 : Forces 17 181 18 [1,3,0,15,14,16,8,17,12,10,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 29 ?_
  decide +kernel

theorem step174056 : Forces 17 181 19 [1,3,0,15,14,16,8,0,12,10,9,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174057 : Forces 17 181 19 [1,3,18,15,14,16,8,0,12,10,9,17,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 36 ?_
  decide +kernel

theorem step174058 : Forces 17 181 19 [1,3,0,15,14,16,8,18,12,10,9,17,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step174059 : Forces 17 181 19 [1,3,0,15,14,16,8,0,12,10,9,17,18,6,5,2] [] Required := by
  refine collision 8 11 12 16 31 ?_
  decide +kernel

theorem step162638 : Forces 17 181 18 [1,3,0,15,14,16,8,0,12,10,9,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step174056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174057⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162639 : Forces 17 181 18 [1,3,0,15,14,16,8,0,12,10,9,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step138745 : Forces 17 181 17 [1,3,0,15,14,16,8,0,12,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step162635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162636⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162637⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162638⟩, step162639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138746 : Forces 17 181 17 [1,3,0,15,14,0,8,16,12,10,9,0,0,6,5,2] [] Required := by
  refine priced 10002 [(476,p 0x4309cc58d62863124c831439882c518828c2),(953,p 0x10b66316318a22398a24418820c2),(952,p 0xc630318c)] ?_
  decide +kernel

theorem step162640 : Forces 17 181 18 [1,3,0,15,14,0,8,0,12,10,9,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e549314398834618830c2),(4,p 0x8506b0835635aa2e5a0e548314398834618830c2),(12,p 0x8506b0735635aa2e520e4c8314398834518828c2),(8,p 0x109ad615250722398a24418820c2),(4,p 0x1ad69121071e318a1c318818c2),(2,p 0x1ad688420318c1c318818c2)] ?_
  decide +kernel

theorem step162641 : Forces 17 181 18 [1,3,17,15,14,0,8,0,12,10,9,16,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 35 ?_
  decide +kernel

theorem step162642 : Forces 17 181 18 [1,3,0,15,14,17,8,0,12,10,9,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step162643 : Forces 17 181 18 [1,3,0,15,14,0,8,17,12,10,9,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step162644 : Forces 17 181 18 [1,3,0,15,14,0,8,0,12,10,9,16,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e549314398834618830c2),(4,p 0x2e5a0e548314398834618830c2),(12,p 0x2e520e4c8314398834518828c2),(8,p 0x15250722398a24418820c2),(4,p 0x1121071e318a1c318818c2),(2,p 0x8420318c1c318818c2)] ?_
  decide +kernel

theorem step138747 : Forces 17 181 17 [1,3,0,15,14,0,8,0,12,10,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step162640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162641⟩, True.intro⟩, True.intro⟩, step162642⟩, True.intro⟩, step162643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138748 : Forces 17 181 17 [1,3,0,15,14,0,8,0,12,10,9,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step109824 : Forces 17 181 16 [1,3,0,15,14,0,8,0,12,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138744⟩, True.intro⟩, True.intro⟩, step138745⟩, True.intro⟩, step138746⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138747⟩, step138748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109825 : Forces 17 181 16 [1,3,0,0,14,15,8,0,12,10,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(392,p 0x2185062c8314398932620e2d061482913c718838c2),(784,p 0x1f64c62c990838b1c318818c2),(589,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step109826 : Forces 17 181 16 [1,3,0,0,14,0,8,15,12,10,9,0,0,6,5,2] [] Required := by
  refine priced 10000 [(111,p 0x2185062c8314358918c40c61cb9462913c718838c2),(667,p 0x861398b18c50c624990628f2c518828c2),(222,p 0x42d98c58c62888e628b24418820c2),(333,p 0x1b318c0e63091c318818c2)] ?_
  decide +kernel

theorem step109827 : Forces 17 181 16 [1,3,0,0,14,0,8,0,12,10,9,15,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x10a0d6106ac6b545cb41c990628f2c518828c2),(1333,p 0x1ad69121070e63091c318818c2),(1333,p 0x63182108)] ?_
  decide +kernel

theorem step109828 : Forces 17 181 16 [1,3,0,0,14,0,8,0,12,10,9,0,15,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x3663164c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step88517 : Forces 17 181 15 [1,3,0,0,14,0,8,0,12,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109823⟩, step109824⟩, True.intro⟩, step109825⟩, True.intro⟩, step109826⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109827⟩, step109828⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88518 : Forces 17 181 15 [1,3,0,0,0,14,8,0,12,10,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step88519 : Forces 17 181 15 [1,3,0,0,0,0,8,14,12,10,9,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step88520 : Forces 17 181 15 [1,3,0,0,0,0,8,0,12,10,9,14,0,6,5,2] [] Required := by
  refine priced 9998 [(769,p 0x2141ac1ed58d6a8b94839344f2c518828c2),(769,p 0xd6b4890838f2c91c318818c2),(770,p 0x21081a59218c6),(769,p 0x6962108)] ?_
  decide +kernel

theorem step88521 : Forces 17 181 15 [1,3,0,0,0,0,8,0,12,10,9,0,14,6,5,2] [] Required := by
  refine priced 9999 [(256,p 0x21418b20c50d624c9683954cf2c518828c2),(513,p 0x6cc62ca92838f34b1c318818c2),(1795,p 0x64c62c890838f3491c318818c2),(257,p 0x318c10840d2c91c318818c2)] ?_
  decide +kernel

theorem step71443 : Forces 17 181 14 [1,3,0,0,0,0,8,0,12,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step88514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88515⟩, step88516⟩, step88517⟩, step88518⟩, True.intro⟩, step88519⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88520⟩, step88521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52790 : Forces 17 181 13 [1,3,0,0,0,0,8,0,12,10,9,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71443
  decide +kernel

theorem step52791 : Forces 17 181 13 [1,3,0,0,0,0,8,0,0,10,9,12,0,6,5,2] [] Required := by
  refine priced 9998 [(55,p 0x8506b0835641aa3ac9883974d13c718838c2),(55,p 0x8506b0835641aa32c9683954513c618830c2),(83,p 0x8506b0835639aa32c96839544f34518828c2),(468,p 0x8506b0835639aa32b94839344f34518828c2),(413,p 0x35ad2a890838f2c91c318818c2),(1708,p 0x1321081a59218c6)] ?_
  decide +kernel

theorem step52792 : Forces 17 181 13 [1,3,0,0,0,0,8,0,0,10,9,0,12,6,5,2] [] Required := by
  refine priced 10002 [(235,p 0x428316398a32b9683954d134518828c2),(236,p 0x427316358a32b94839344f34518828c2),(235,p 0x427316358a32b94839344f2c518828c2),(470,p 0x19318b2a890838f3491c318818c2),(589,p 0xc630990840d2c91c318818c2),(470,p 0x4c84206962108)] ?_
  decide +kernel

theorem step11771 : Forces 17 181 11 [1,3,0,0,0,0,8,0,0,0,9,10,0,6,5,2] [] Required := by
  refine priced 9998 [(138,p 0x10a0d6106ad0b2c9883954d13c718838c2),(83,p 0x10a0d6106aceb2c9883954d13c618830c2),(552,p 0x10a0d6106accb2b94839344f2c518828c2),(37,p 0xbaa890838f2cb1c318818c2),(240,p 0xbaa890838f2c91c318818c2),(37,p 0xba6890838f2c91c318818c2),(276,p 0x2a990840f2c91c318818c2),(37,p 0x2a990840d2c91c318818c2),(221,p 0x5494a42108)] ?_
  decide +kernel

theorem step11772 : Forces 17 181 11 [1,3,0,0,0,0,8,0,0,0,9,0,10,6,5,2] [] Required := by
  refine priced 10002 [(291,p 0x85062cdb2b96839544f34618830c2),(389,p 0x84e62cdb2b94839344f34518828c2),(194,p 0x74d62cbaea9283913cb24418820c2),(97,p 0x6cd62cbae99283913cb24418820c2),(97,p 0x6cc62cbaa992838f34b1c318818c2),(97,p 0xd630baa992838f34b1c318818c2),(97,p 0xc630baa890838f3491c318818c2)] ?_
  decide +kernel

theorem step11773 : Forces 17 181 11 [1,3,0,0,0,0,8,0,0,0,0,9,0,6,5,2] [10] Required := by
  refine priced 282 [(4,p 0x2141ac42db2c9683954cf34618830c2),(4,p 0x2141ac42db2b96839544f34618830c2),(12,p 0x2141ac3adb2b94839344f34518828c2),(8,p 0x2135ac32caea9283913cb24418820c2),(4,p 0x35ad32baa890838f3491c318818c2),(2,p 0xd6b4baa990840d2c91c318818c2)] ?_
  decide +kernel

theorem step11774 : Forces 17 181 11 [1,3,10,0,0,0,8,0,0,0,0,9,0,6,5,2] [] Required := by
  refine collision 1 3 13 16 13 ?_
  decide +kernel

theorem step11775 : Forces 17 181 11 [1,3,0,10,0,0,8,0,0,0,0,9,0,6,5,2] [] Required := by
  refine priced 10002 [(718,p 0x10a0d61d6595ca41c9a239482c518828c2),(143,p 0x10a0d61d65954a41c89e39482c518828c2),(144,p 0x10a0d61b65754941c89e39482c518828c2),(48,p 0x1cd6995d54c841c79a294824418820c2),(95,p 0x2eaa6421034529418c6),(574,p 0xbaa990840631818c6),(144,p 0xb94a508420318c),(574,p 0x5ca528318c)] ?_
  decide +kernel

theorem step11776 : Forces 17 181 11 [1,3,0,0,10,0,8,0,0,0,0,9,0,6,5,2] [] Required := by
  refine priced 10005 [(115,p 0x10a0d62185b64c41ca9262913c718838c2),(345,p 0x10a0d61d6595ca41c990628f2c518828c2),(460,p 0x10a0d61d65954a41c890628f2c518828c2),(1034,p 0xbaa990840631818c6),(115,p 0xa528318c)] ?_
  decide +kernel

theorem step52793 : Forces 17 181 13 [1,3,0,0,0,10,8,0,0,0,0,9,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10a0d6216d964b41c520c4cf34618830c2),(4,p 0x10a0d6216d95cb41c520c44f34618830c2),(12,p 0x10a0d61d6d95ca41c4a0c44f34518828c2),(8,p 0x109ad61965754941c420c3cb24418820c2),(4,p 0xd6b4caeaa2420e3491c318818c2),(2,p 0x35ad2eaa642102c91c318818c2)] ?_
  decide +kernel

theorem step52794 : Forces 17 181 13 [1,3,12,0,0,10,8,0,0,0,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6975532108162108)] ?_
  decide +kernel

theorem step52795 : Forces 17 181 13 [1,3,0,12,0,10,8,0,0,0,0,9,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x8506b0fb2caa520e25062239482c518828c2),(1,p 0xbaa990840529418c6),(1,p 0x5d54c842018c6),(1,p 0x5294)] ?_
  decide +kernel

theorem step52796 : Forces 17 181 13 [1,3,0,0,12,10,8,0,0,0,0,9,0,6,5,2] [] Required := by
  refine priced 10004 [(319,p 0x8506b10becb25a0e29061482913c718838c2),(32,p 0x8506b10b6cae520e290612829134618830c2),(127,p 0x8506b10b6caa520e250610828f2c518828c2),(288,p 0x8506b0db2baa520e250610828f2c418820c2),(191,p 0x35ad2eaa689083891c318818c2),(367,p 0xd6b4baa99084091c318818c2),(829,p 0xbaa4a52)] ?_
  decide +kernel

theorem step52797 : Forces 17 181 13 [1,3,0,0,0,10,8,12,0,0,0,9,0,6,5,2] [] Required := by
  refine priced 9999 [(533,p 0x8506b10bac98940b49c524c4d134618830c2),(267,p 0x84f6b0cb2b94940949c4a4c3cd24418820c2),(667,p 0xd6b4baa4a522c91c318818c2),(266,p 0xa5282108)] ?_
  decide +kernel

theorem step52798 : Forces 17 181 13 [1,3,0,0,0,10,8,0,12,0,0,9,0,6,5,2] [] Required := by
  refine priced 10001 [(667,p 0x8506b0eb2629254a41c4a0c44f2c518828c2),(333,p 0x8506b0db2629254941c4a0c3cd24418820c2),(333,p 0x6b5a657294922420e3491c318818c2),(1000,p 0xb94a50842059218c6),(334,p 0x2e5294)] ?_
  decide +kernel

theorem step88522 : Forces 17 181 15 [1,3,0,0,0,10,8,0,0,12,0,9,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41c520c4cf34618830c2),(4,p 0x8506b109ab5195cb41c520c44f34618830c2),(12,p 0x8506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x84d6b0c98b51754941c420c3cb24418820c2),(4,p 0x6b5a64b5a8aa2420e3491c318818c2),(2,p 0x6b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step88523 : Forces 17 181 15 [1,3,14,0,0,10,8,0,0,12,0,9,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step88524 : Forces 17 181 15 [1,3,0,14,0,10,8,0,0,12,0,9,0,6,5,2] [] Required := by
  refine priced 10002 [(556,p 0x42835874c5a8caa520e25062239482c518828c2),(555,p 0x42835864c5a8baa4a0e21061e314824418820c2),(1667,p 0xb5ac990840529418c6)] ?_
  decide +kernel

theorem step88525 : Forces 17 181 15 [1,3,0,0,14,10,8,0,0,12,0,9,0,6,5,2] [] Required := by
  refine priced 10003 [(164,p 0x4283588505a8eb2620e2d061482913c718838c2),(656,p 0x42835874c5a8caa520e250610828f2c518828c2),(164,p 0x1ad6992d6a2a89083891c318818c2),(327,p 0x6b5a316b2689083891c318818c2),(164,p 0x16b59321081218c6)] ?_
  decide +kernel

theorem step88526 : Forces 17 181 15 [1,3,0,0,0,10,8,14,0,12,0,9,0,6,5,2] [] Required := by
  refine priced 9997 [(196,p 0x4283588505a8c98940b49c524c4d13c718838c2),(588,p 0x4283586cc5a8b94940949c4a4c44d24418820c2),(196,p 0x213dac3262d45ca4a04a4e3cd24418820c2),(196,p 0x1ad68c5ac4a522c91c318818c2),(1765,p 0x16b5894a459218c6)] ?_
  decide +kernel

theorem step109829 : Forces 17 181 16 [1,3,0,0,0,10,8,0,14,12,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step109830 : Forces 17 181 16 [1,3,15,0,0,10,8,0,14,12,0,9,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step109831 : Forces 17 181 16 [1,3,0,15,0,10,8,0,14,12,0,9,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac3262d42d692a4a0e21061e314824418820c2),(2,p 0x2d6b10840529418c6)] ?_
  decide +kernel

theorem step138749 : Forces 17 181 17 [1,3,0,0,15,10,8,0,14,12,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step138750 : Forces 17 181 17 [1,3,16,0,15,10,8,0,14,12,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step138751 : Forces 17 181 17 [1,3,0,16,15,10,8,0,14,12,0,9,0,6,5,2] [] Required := by
  refine priced 10004 [(328,p 0x10a0d621416a1ab4992d0714830a41442083c718838c2),(492,p 0x8506b0d98b50c5a4a948389418420a2c518828c2),(328,p 0x16b58842018c6),(327,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step138752 : Forces 17 181 17 [1,3,0,0,15,10,8,16,14,12,0,9,0,6,5,2] [] Required := by
  refine priced 50 [(1,p 0x8506b10a0b50d5a462d0316716b3113c718838c2),(4,p 0x10a0d619316a16b48d24418820c2),(1,p 0xd6b4b96b5091c318818c2),(8,p 0x2d6b1218c6)] ?_
  decide +kernel

theorem step138753 : Forces 17 181 17 [1,3,0,0,15,10,8,0,14,12,16,9,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step138754 : Forces 17 181 17 [1,3,0,0,15,10,8,0,14,12,0,9,16,6,5,2] [] Required := by
  refine collision 4 6 11 13 25 ?_
  decide +kernel

theorem step109832 : Forces 17 181 16 [1,3,0,0,15,10,8,0,14,12,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step138749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138750⟩, step138751⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138752⟩, True.intro⟩, True.intro⟩, step138753⟩, True.intro⟩, step138754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109833 : Forces 17 181 16 [1,3,0,0,0,10,8,15,14,12,0,9,0,6,5,2] [] Required := by
  refine priced 10005 [(323,p 0x10a0d621396a18b48c5a05ace4d134618830c2),(645,p 0x42835864c5a85ad23cd24418820c2),(322,p 0xd6b462d63491c318818c2),(1291,p 0xb5ac59218c6)] ?_
  decide +kernel

theorem step109834 : Forces 17 181 16 [1,3,0,0,0,10,8,0,14,12,15,9,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b06b5654941c420c3cd24418820c2),(3,p 0x842059218c6)] ?_
  decide +kernel

theorem step109835 : Forces 17 181 16 [1,3,0,0,0,10,8,0,14,12,0,9,15,6,5,2] [] Required := by
  refine collision 8 10 12 15 26 ?_
  decide +kernel

theorem step88527 : Forces 17 181 15 [1,3,0,0,0,10,8,0,14,12,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step109829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109830⟩, step109831⟩, step109832⟩, True.intro⟩, True.intro⟩, step109833⟩, True.intro⟩, True.intro⟩, step109834⟩, True.intro⟩, step109835⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88528 : Forces 17 181 15 [1,3,0,0,0,10,8,0,0,12,14,9,0,6,5,2] [] Required := by
  refine priced 10001 [(491,p 0x42835841ab20d51b64c41c5a0c4d13c718838c2),(122,p 0x2141ac1ad59754941c4a0c3cd24418820c2),(553,p 0x35ad2642102c91c318818c2),(245,p 0x1321081218c6)] ?_
  decide +kernel

theorem step88529 : Forces 17 181 15 [1,3,0,0,0,10,8,0,0,12,0,9,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41c520c4cf34618830c2),(4,p 0x109ab5195cb41c520c44f34618830c2),(12,p 0xe9ab5195ca41c4a0c44f34518828c2),(8,p 0xc98b51754941c420c3cb24418820c2),(4,p 0x64b5a8aa2420e3491c318818c2),(2,p 0x2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step71444 : Forces 17 181 14 [1,3,0,0,0,10,8,0,0,12,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step88522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88523⟩, step88524⟩, step88525⟩, True.intro⟩, True.intro⟩, step88526⟩, step88527⟩, True.intro⟩, step88528⟩, True.intro⟩, step88529⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52799 : Forces 17 181 13 [1,3,0,0,0,10,8,0,0,12,0,9,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71444
  decide +kernel

theorem step52800 : Forces 17 181 13 [1,3,0,0,0,10,8,0,0,0,12,9,0,6,5,2] [] Required := by
  refine priced 9996 [(253,p 0x8506b0835685b64b41c5a0c4d13c718838c2),(253,p 0x8506b083566595ca41c4a0c44f2c518828c2),(253,p 0x8506b06b5665754941c4a0c3cd24418820c2),(380,p 0xd6b4aa642102c91c318818c2),(1266,p 0x154c842059218c6)] ?_
  decide +kernel

theorem step52801 : Forces 17 181 13 [1,3,0,0,0,10,8,0,0,0,0,9,12,6,5,2] [] Required := by
  refine collision 5 7 12 14 18 ?_
  decide +kernel

theorem step28745 : Forces 17 181 12 [1,3,0,0,0,10,8,0,0,0,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step52793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52794⟩, step52795⟩, step52796⟩, True.intro⟩, True.intro⟩, step52797⟩, step52798⟩, step52799⟩, step52800⟩, True.intro⟩, step52801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11777 : Forces 17 181 11 [1,3,0,0,0,10,8,0,0,0,0,9,0,6,5,2] [] Required := by
  refine advance 13 15 ?_ step28745
  decide +kernel

theorem step11778 : Forces 17 181 11 [1,3,0,0,0,0,8,10,0,0,0,9,0,6,5,2] [] Required := by
  refine priced 10001 [(448,p 0x10a0d61f6d92d2814939344f2c518828c2),(45,p 0x10a0d61d657292814939344d2c418820c2),(314,p 0x10a0d61b657292814939144d2c418820c2),(45,p 0x10a0d61b657292814939144d24418820c2),(90,p 0x10a0d619655292812939144d24418820c2),(224,p 0x35ad2ea92948f2c91c318818c2),(1973,p 0x5d525291a59218c6),(45,p 0x5ca528318c)] ?_
  decide +kernel

theorem step11779 : Forces 17 181 11 [1,3,0,0,0,0,8,0,10,0,0,9,0,6,5,2] [] Required := by
  refine priced 9999 [(952,p 0x10a0d61d64c524b94839344f2c518828c2),(477,p 0x6b5a655294910840f2c91c318818c2),(476,p 0x5ca528318c)] ?_
  decide +kernel

theorem step52802 : Forces 17 181 13 [1,3,0,0,0,0,8,0,0,10,0,9,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10a0d621356a32c9683954cf34618830c2),(4,p 0x10a0d621356a32b96839544f34618830c2),(12,p 0x10a0d61d356a32b94839344f34518828c2),(8,p 0x109ad619316a2ea9283913cb24418820c2),(4,p 0x1ad6992d6a2a890838f3491c318818c2),(2,p 0x1ad68b5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step52803 : Forces 17 181 13 [1,3,12,0,0,0,8,0,0,10,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84206962108)] ?_
  decide +kernel

end Pure17L181
