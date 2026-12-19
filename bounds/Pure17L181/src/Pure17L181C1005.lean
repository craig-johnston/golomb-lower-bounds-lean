import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step53000 : Forces 17 181 13 [1,3,0,0,9,0,0,0,8,0,10,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c283166cc524caea92628f34618830c2),(4,p 0x10c283166cc524baea90628f34618830c2),(12,p 0x10c273166cc524baa990628f34518828c2),(8,p 0x10b6631664b524aa688e628b24418820c2),(4,p 0xdb263165ca5248a278c62891c318818c2),(2,p 0x366318294a2278c63091c318818c2)] ?_
  decide +kernel

theorem step53001 : Forces 17 181 13 [1,3,12,0,9,0,0,0,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a5113c63182108)] ?_
  decide +kernel

theorem step53002 : Forces 17 181 13 [1,3,0,12,9,0,0,0,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x861398b3262925d54c8314398834518828c2)] ?_
  decide +kernel

theorem step53003 : Forces 17 181 13 [1,3,0,0,9,12,0,0,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 10002 [(394,p 0x861418b36629265728e612728f34618830c2),(99,p 0x861418b3662925d524e612728f34618830c2),(158,p 0x8613d8b3262925d524e612728f34618830c2),(197,p 0x859318b2e5a924d11ce60e728b1c318818c2),(533,p 0x3ac98c59729492678e730b1c318818c2),(79,p 0x14a50739c2108),(118,p 0x39ce)] ?_
  decide +kernel

theorem step88930 : Forces 17 181 15 [1,3,0,0,9,0,12,0,8,0,10,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41ca92628f34618830c2),(4,p 0x861418b3662925cb41ca90628f34618830c2),(12,p 0x861398b3662925ca41c990628f34518828c2),(8,p 0x85b318b325a9254941c88e628b24418820c2),(4,p 0x6d9318b2e529244841c78c62891c318818c2),(2,p 0x6cc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step88931 : Forces 17 181 15 [1,3,14,0,9,0,12,0,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x366318294a1084063182108)] ?_
  decide +kernel

theorem step88932 : Forces 17 181 15 [1,3,0,14,9,0,12,0,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x4309cc59931492e520e4c831439882c518828c2),(278,p 0x42e98c5992d492a4a0e44731439882c518828c2),(556,p 0xa528318c)] ?_
  decide +kernel

theorem step110550 : Forces 17 181 16 [1,3,0,0,9,14,12,0,8,0,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290612828f34618830c2),(4,p 0x430a0c59b31492e5a0e290610828f34618830c2),(12,p 0x4309cc59b31492e520e250610828f34518828c2),(8,p 0x216cc62cc96a495250710830b24418820c2),(4,p 0xdb263165ca52489083891c318818c2),(2,p 0x366318294a1084091c318818c2)] ?_
  decide +kernel

theorem step110551 : Forces 17 181 16 [1,3,15,0,9,14,12,0,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a5084202108)] ?_
  decide +kernel

theorem step110552 : Forces 17 181 16 [1,3,0,15,9,14,12,0,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 10000 [(185,p 0x2185062cd98a4972d0714830941442083c718838c2),(185,p 0x10c27b1664c524b948389418420a34618830c2),(556,p 0x10c2731664c524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step110553 : Forces 17 181 16 [1,3,0,0,9,14,12,15,8,0,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step110554 : Forces 17 181 16 [1,3,0,0,9,14,12,0,8,15,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step110555 : Forces 17 181 16 [1,3,0,0,9,14,12,0,8,0,10,15,0,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x2141ac20d59b31492e5a0e250612828f34618830c2),(666,p 0x735a5ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step110556 : Forces 17 181 16 [1,3,0,0,9,14,12,0,8,0,10,0,15,6,5,2] [] Required := by
  refine collision 5 7 12 15 26 ?_
  decide +kernel

theorem step88933 : Forces 17 181 15 [1,3,0,0,9,14,12,0,8,0,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110551⟩, step110552⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110553⟩, True.intro⟩, step110554⟩, True.intro⟩, step110555⟩, step110556⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88934 : Forces 17 181 15 [1,3,0,0,9,0,12,14,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 33 [(3,p 0x4309cc599314916a40a51c990628f2c518828c2),(1,p 0xeb263165ca52478c628b1c318818c2),(1,p 0x36631854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step110557 : Forces 17 181 16 [1,3,0,0,9,0,12,0,8,14,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step110558 : Forces 17 181 16 [1,3,15,0,9,0,12,0,8,14,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step110559 : Forces 17 181 16 [1,3,0,15,9,0,12,0,8,14,10,0,0,6,5,2] [] Required := by
  refine collision 3 5 9 11 24 ?_
  decide +kernel

theorem step110560 : Forces 17 181 16 [1,3,0,0,9,15,12,0,8,14,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step110561 : Forces 17 181 16 [1,3,0,0,9,0,12,15,8,14,10,0,0,6,5,2] [] Required := by
  refine priced 9999 [(417,p 0x8613d8b18c50c624990628f2c518828c2),(416,p 0x861358b18c50c624990628f2c518828c2),(834,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step139553 : Forces 17 181 17 [1,3,0,0,9,0,12,0,8,14,10,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step163160 : Forces 17 181 18 [1,3,16,0,9,0,12,0,8,14,10,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step163161 : Forces 17 181 18 [1,3,16,17,9,0,12,0,8,14,10,15,0,6,5,2] [] Required := by
  refine priced 10005 [(435,p 0x42835841ab1ad5172d0726418a1cc40c61863083182),(435,p 0x42835839ab2e520e4483143988),(1304,p 0x8420318c)] ?_
  decide +kernel

theorem step174167 : Forces 17 181 19 [1,3,16,0,9,17,12,0,8,14,10,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad5192d0714830941478c41862083102),(4,p 0x42835841ab1ad5172d0714830841478c41862083102),(12,p 0x42835839ab1ad517290712830841478c41852082902),(8,p 0x84d6b0a92838841858841842082102),(4,p 0x6b5a44841c2108),(2,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step174168 : Forces 17 181 19 [1,3,16,18,9,17,12,0,8,14,10,15,0,6,5,2] [] Required := by
  refine collision 0 5 8 12 47 ?_
  decide +kernel

theorem step174169 : Forces 17 181 19 [1,3,16,0,9,17,12,18,8,14,10,15,0,6,5,2] [] Required := by
  refine collision 5 8 8 12 47 ?_
  decide +kernel

theorem step174170 : Forces 17 181 19 [1,3,16,0,9,17,12,0,8,14,10,15,18,6,5,2] [] Required := by
  refine collision 5 7 12 15 29 ?_
  decide +kernel

theorem step163162 : Forces 17 181 18 [1,3,16,0,9,17,12,0,8,14,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step174167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174168⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174169⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174170⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163163 : Forces 17 181 18 [1,3,16,0,9,0,12,17,8,14,10,15,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step163164 : Forces 17 181 18 [1,3,16,0,9,0,12,0,8,14,10,15,17,6,5,2] [] Required := by
  refine collision 8 11 11 13 32 ?_
  decide +kernel

theorem step139554 : Forces 17 181 17 [1,3,16,0,9,0,12,0,8,14,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step163160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step163161⟩, True.intro⟩, step163162⟩, True.intro⟩, step163163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163164⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139555 : Forces 17 181 17 [1,3,0,16,9,0,12,0,8,14,10,15,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 25 ?_
  decide +kernel

theorem step139556 : Forces 17 181 17 [1,3,0,0,9,16,12,0,8,14,10,15,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step139557 : Forces 17 181 17 [1,3,0,0,9,0,12,16,8,14,10,15,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step139558 : Forces 17 181 17 [1,3,0,0,9,0,12,0,8,14,10,15,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step110562 : Forces 17 181 16 [1,3,0,0,9,0,12,0,8,14,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step139553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139554⟩, step139555⟩, True.intro⟩, step139556⟩, True.intro⟩, step139557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139558⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110563 : Forces 17 181 16 [1,3,0,0,9,0,12,0,8,14,10,0,15,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x3263164c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step88935 : Forces 17 181 15 [1,3,0,0,9,0,12,0,8,14,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110558⟩, step110559⟩, True.intro⟩, step110560⟩, True.intro⟩, step110561⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110562⟩, step110563⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110564 : Forces 17 181 16 [1,3,0,0,9,0,12,0,8,0,10,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41ca92628f34618830c2),(4,p 0x42835841ab3662925cb41ca90628f34618830c2),(12,p 0x42835839ab3662925ca41c990628f34518828c2),(8,p 0x2135ac325a9254941c88e628b24418820c2),(4,p 0x35ad2e529244841c78c62891c318818c2),(2,p 0xd6b4529421080c63091c318818c2)] ?_
  decide +kernel

theorem step110565 : Forces 17 181 16 [1,3,15,0,9,0,12,0,8,0,10,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a294a1084063182108)] ?_
  decide +kernel

theorem step110566 : Forces 17 181 16 [1,3,0,15,9,0,12,0,8,0,10,14,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 24 ?_
  decide +kernel

theorem step110567 : Forces 17 181 16 [1,3,0,0,9,15,12,0,8,0,10,14,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step110568 : Forces 17 181 16 [1,3,0,0,9,0,12,15,8,0,10,14,0,6,5,2] [] Required := by
  refine priced 9999 [(333,p 0x2141ac20d59b314918a40b51ca92628f34618830c2),(167,p 0x2141ac20d59b314918a40b51c992628f34618830c2),(333,p 0x2141ac1cd599314916a40a51c990628d2c518828c2),(167,p 0x6b5a5ca52468c628b1c318818c2),(167,p 0x294a0c63091c318818c2)] ?_
  decide +kernel

theorem step139559 : Forces 17 181 17 [1,3,0,0,9,0,12,0,8,15,10,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step139560 : Forces 17 181 17 [1,3,16,0,9,0,12,0,8,15,10,14,0,6,5,2] [] Required := by
  refine priced 9997 [(833,p 0x42835841ab2e520e4c831478a41852082902),(1667,p 0x1084063182108)] ?_
  decide +kernel

theorem step139561 : Forces 17 181 17 [1,3,0,16,9,0,12,0,8,15,10,14,0,6,5,2] [] Required := by
  refine collision 3 5 9 11 25 ?_
  decide +kernel

theorem step139562 : Forces 17 181 17 [1,3,0,0,9,16,12,0,8,15,10,14,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step139563 : Forces 17 181 17 [1,3,0,0,9,0,12,16,8,15,10,14,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step139564 : Forces 17 181 17 [1,3,0,0,9,0,12,0,8,15,10,14,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64b41ca92628f34618830c2),(4,p 0x5cb41ca90628f34618830c2),(12,p 0x5ca41c990628f34518828c2),(8,p 0x54941c88e628b24418820c2),(4,p 0x44841c78c62891c318818c2),(2,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step110569 : Forces 17 181 16 [1,3,0,0,9,0,12,0,8,15,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step139559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139560⟩, step139561⟩, True.intro⟩, step139562⟩, True.intro⟩, step139563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110570 : Forces 17 181 16 [1,3,0,0,9,0,12,0,8,0,10,14,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x36629264b41ca92628f34618830c2),(4,p 0x3662925cb41ca90628f34618830c2),(12,p 0x3662925ca41c990628f34518828c2),(8,p 0x325a9254941c88e628b24418820c2),(4,p 0x2e529244841c78c62891c318818c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step88936 : Forces 17 181 15 [1,3,0,0,9,0,12,0,8,0,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step110564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110565⟩, step110566⟩, True.intro⟩, step110567⟩, True.intro⟩, step110568⟩, True.intro⟩, step110569⟩, True.intro⟩, True.intro⟩, step110570⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88937 : Forces 17 181 15 [1,3,0,0,9,0,12,0,8,0,10,0,14,6,5,2] [] Required := by
  refine priced 9999 [(408,p 0x21418b3662925ca41c992628f34518828c2),(408,p 0x21398b3262925ca41c990628f34518828c2),(408,p 0x318c2e52924c841c78c628b1c318818c2),(205,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step71495 : Forces 17 181 14 [1,3,0,0,9,0,12,0,8,0,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step88930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88931⟩, step88932⟩, True.intro⟩, step88933⟩, True.intro⟩, step88934⟩, True.intro⟩, step88935⟩, True.intro⟩, step88936⟩, step88937⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53004 : Forces 17 181 13 [1,3,0,0,9,0,12,0,8,0,10,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71495
  decide +kernel

theorem step53005 : Forces 17 181 13 [1,3,0,0,9,0,0,12,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 9999 [(392,p 0x861418b36629231482ea92629134618830c2),(392,p 0x861398b3262922d482a990628d2c518828c2),(392,p 0xe98c61729492268c628b1c318818c2),(197,p 0xd98c60a52878c63091c318818c2)] ?_
  decide +kernel

theorem step88938 : Forces 17 181 15 [1,3,0,0,9,0,0,0,8,12,10,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624caea92628f34618830c2),(4,p 0x861418b1ac50c624baea90628f34618830c2),(12,p 0x861398b1ac50c624baa990628f34518828c2),(8,p 0x42d98c58c628aa688e628b24418820c2),(4,p 0x1b64c62c8a278c62891c318818c2),(2,p 0x1b318c2278c63091c318818c2)] ?_
  decide +kernel

theorem step88939 : Forces 17 181 15 [1,3,14,0,9,0,0,0,8,12,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6113c63182108)] ?_
  decide +kernel

theorem step110571 : Forces 17 181 16 [1,3,0,14,9,0,0,0,8,12,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d6286312657549314398834618830c2),(4,p 0x430a0c58d62863125d7548314398834618830c2),(12,p 0x4309cc58d62863125d54c8314398834518828c2),(8,p 0x10b66316318a2a9a2398a24418820c2),(4,p 0x6d9318b2289e318a1c318818c2),(2,p 0x6cc63089e318c1c318818c2)] ?_
  decide +kernel

theorem step110572 : Forces 17 181 16 [1,3,15,14,9,0,0,0,8,12,10,0,0,6,5,2] [] Required := by
  refine priced 10003 [(136,p 0x2185062c6b14318932baa498a1cc40c61863083182),(137,p 0x2185062c6b1431892ebaa418a1cc40c61863083182),(409,p 0x861398b1ac50c624baa99062873103186),(273,p 0x10b66316318a2a9a2398a),(136,p 0x6d9318b2289e318a),(454,p 0x6cc63089e318c)] ?_
  decide +kernel

theorem step139565 : Forces 17 181 17 [1,3,0,14,9,15,0,0,8,12,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b14318932b94730939439c834618830c2),(4,p 0x2185062c6b1431892eb94730839439c834618830c2),(12,p 0x2184e62c6b1431892ea92730839439c834518828c2),(8,p 0x85b318b18c5154c839839ca24418820c2),(4,p 0x1b64c62c8a239cc1c318818c2),(2,p 0x1b318c2239ce1c318818c2)] ?_
  decide +kernel

theorem step139566 : Forces 17 181 17 [1,3,16,14,9,15,0,0,8,12,10,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 30 ?_
  decide +kernel

theorem step163165 : Forces 17 181 18 [1,3,0,14,9,15,16,0,8,12,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step163166 : Forces 17 181 18 [1,3,17,14,9,15,16,0,8,12,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step174171 : Forces 17 181 19 [1,3,0,14,9,15,16,17,8,12,10,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624631034618830c2),(4,p 0x430a0c58d628631234618830c2),(12,p 0x4309cc58d628631234518828c2),(8,p 0x216cc62c631424418820c2),(4,p 0xdb263161c318818c2),(2,p 0x3663181c318818c2)] ?_
  decide +kernel

theorem step174172 : Forces 17 181 19 [1,3,18,14,9,15,16,17,8,12,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 22 ?_
  decide +kernel

theorem step174173 : Forces 17 181 19 [1,3,0,14,9,15,16,17,8,12,10,18,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 40 ?_
  decide +kernel

theorem step174174 : Forces 17 181 19 [1,3,0,14,9,15,16,17,8,12,10,0,18,6,5,2] [] Required := by
  refine collision 5 7 12 16 31 ?_
  decide +kernel

theorem step163167 : Forces 17 181 18 [1,3,0,14,9,15,16,17,8,12,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step174171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174172⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174173⟩, step174174⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163168 : Forces 17 181 18 [1,3,0,14,9,15,16,0,8,12,10,17,0,6,5,2] [] Required := by
  refine priced 10006 [(556,p 0x2141ac20d58e6a8c9683894184a0a34618830c2),(1111,p 0xe6b44a101c318818c2)] ?_
  decide +kernel

theorem step163169 : Forces 17 181 18 [1,3,0,14,9,15,16,0,8,12,10,0,17,6,5,2] [] Required := by
  refine collision 8 11 12 16 30 ?_
  decide +kernel

theorem step139567 : Forces 17 181 17 [1,3,0,14,9,15,16,0,8,12,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step163165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163167⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163168⟩, step163169⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139568 : Forces 17 181 17 [1,3,0,14,9,15,0,16,8,12,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step139569 : Forces 17 181 17 [1,3,0,14,9,15,0,0,8,12,10,16,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 38 ?_
  decide +kernel

theorem step139570 : Forces 17 181 17 [1,3,0,14,9,15,0,0,8,12,10,0,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step110573 : Forces 17 181 16 [1,3,0,14,9,15,0,0,8,12,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step139565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139566⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139567⟩, step139568⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139569⟩, step139570⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110574 : Forces 17 181 16 [1,3,0,14,9,0,15,0,8,12,10,0,0,6,5,2] [] Required := by
  refine priced 10000 [(667,p 0x2184e62c631431892e520e4c831439882c518828c2),(333,p 0x2184d62c631431892e520e44731439882c518828c2),(333,p 0x36631825081a318a1c318818c2)] ?_
  decide +kernel

theorem step110575 : Forces 17 181 16 [1,3,0,14,9,0,0,15,8,12,10,0,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step110576 : Forces 17 181 16 [1,3,0,14,9,0,0,0,8,12,10,15,0,6,5,2] [] Required := by
  refine priced 33 [(2,p 0x2141ac20d58e6a86b526574c9314398834618830c2),(3,p 0x35ad2679a318a1c318818c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step110577 : Forces 17 181 16 [1,3,0,14,9,0,0,0,8,12,10,0,15,6,5,2] [] Required := by
  refine priced 9997 [(526,p 0x10a0c58d62863125d54c8314398834518828c2),(1579,p 0x19318b2689e318a1c318818c2)] ?_
  decide +kernel

theorem step88940 : Forces 17 181 15 [1,3,0,14,9,0,0,0,8,12,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110572⟩, True.intro⟩, True.intro⟩, step110573⟩, step110574⟩, step110575⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110576⟩, step110577⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88941 : Forces 17 181 15 [1,3,0,0,9,14,0,0,8,12,10,0,0,6,5,2] [] Required := by
  refine priced 10006 [(135,p 0x430a0c58e6286b1265728e612728f34618830c2),(406,p 0x430a0c58d628631265728e612728f34618830c2),(270,p 0x859318b2688e730b24318818c2),(811,p 0x759318b2678e730b1c318818c2),(540,p 0x739c2108)] ?_
  decide +kernel

theorem step110578 : Forces 17 181 16 [1,3,0,0,9,0,14,0,8,12,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step110579 : Forces 17 181 16 [1,3,15,0,9,0,14,0,8,12,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step139571 : Forces 17 181 17 [1,3,0,15,9,0,14,0,8,12,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step139572 : Forces 17 181 17 [1,3,16,15,9,0,14,0,8,12,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step139573 : Forces 17 181 17 [1,3,0,15,9,16,14,0,8,12,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 11 30 ?_
  decide +kernel

theorem step139574 : Forces 17 181 17 [1,3,0,15,9,0,14,16,8,12,10,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 11 30 ?_
  decide +kernel

theorem step139575 : Forces 17 181 17 [1,3,0,15,9,0,14,0,8,12,10,16,0,6,5,2] [] Required := by
  refine priced 9999 [(370,p 0x8506b0835635aa325a0e549314398834618830c2),(556,p 0x42835835ab2e520e44731431882c518828c2),(185,p 0x6b5a25081a318a1c318818c2)] ?_
  decide +kernel

theorem step139576 : Forces 17 181 17 [1,3,0,15,9,0,14,0,8,12,10,0,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step110580 : Forces 17 181 16 [1,3,0,15,9,0,14,0,8,12,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step139571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139572⟩, True.intro⟩, True.intro⟩, step139573⟩, True.intro⟩, step139574⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139575⟩, step139576⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110581 : Forces 17 181 16 [1,3,0,0,9,15,14,0,8,12,10,0,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x2185062c73143189325a0e290612828f34618830c2),(476,p 0x1f64c62c990838b1c318818c2),(953,p 0x759318b12840b1c318818c2)] ?_
  decide +kernel

theorem step110582 : Forces 17 181 16 [1,3,0,0,9,0,14,15,8,12,10,0,0,6,5,2] [] Required := by
  refine priced 9999 [(417,p 0x8613d8b18c50c624990628f2c518828c2),(416,p 0x861358b18c50c624990628f2c518828c2),(834,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step110583 : Forces 17 181 16 [1,3,0,0,9,0,14,0,8,12,10,15,0,6,5,2] [] Required := by
  refine priced 10001 [(412,p 0x2141ac20d58e6a86b5264b41ca92628f34618830c2),(310,p 0x8506b06b565ca41c88e628d2c518828c2),(515,p 0x1cd68942078c628b1c318818c2),(722,p 0x421018c61218c6),(103,p 0x63182108)] ?_
  decide +kernel

theorem step110584 : Forces 17 181 16 [1,3,0,0,9,0,14,0,8,12,10,0,15,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x3263164c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step88942 : Forces 17 181 15 [1,3,0,0,9,0,14,0,8,12,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110579⟩, step110580⟩, True.intro⟩, step110581⟩, True.intro⟩, step110582⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110583⟩, step110584⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88943 : Forces 17 181 15 [1,3,0,0,9,0,0,14,8,12,10,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step88944 : Forces 17 181 15 [1,3,0,0,9,0,0,0,8,12,10,14,0,6,5,2] [] Required := by
  refine priced 9999 [(190,p 0x42835841ab1cd50d6a4caea92628f34618830c2),(381,p 0x2141ac20d58d6a8caea92628f34618830c2),(191,p 0x10a0d60d6acbaa88e628f2c518828c2),(190,p 0xd6b489e68c628b1c318818c2),(286,p 0x35ad2278c63091c318818c2)] ?_
  decide +kernel

theorem step88945 : Forces 17 181 15 [1,3,0,0,9,0,0,0,8,12,10,0,14,6,5,2] [] Required := by
  refine collision 8 10 12 14 20 ?_
  decide +kernel

theorem step71496 : Forces 17 181 14 [1,3,0,0,9,0,0,0,8,12,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step88938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88939⟩, step88940⟩, True.intro⟩, step88941⟩, step88942⟩, step88943⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88944⟩, step88945⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53006 : Forces 17 181 13 [1,3,0,0,9,0,0,0,8,12,10,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71496
  decide +kernel

theorem step53007 : Forces 17 181 13 [1,3,0,0,9,0,0,0,8,0,10,12,0,6,5,2] [] Required := by
  refine priced 10001 [(511,p 0x8506b083566cc524caea92628f34618830c2),(89,p 0x8506b083566cc524baa990628f34618830c2),(220,p 0x8506b0735664c524baa88e628d2c518828c2),(27,p 0x5ca52489e68c628b1c318818c2),(167,p 0x294a2278c63091c318818c2),(238,p 0x52943c631818c6),(494,p 0x39ce)] ?_
  decide +kernel

theorem step53008 : Forces 17 181 13 [1,3,0,0,9,0,0,0,8,0,10,0,12,6,5,2] [] Required := by
  refine priced 10001 [(62,p 0x4283166cc524caea92628f34618830c2),(246,p 0x4283166cc524bae992628f34618830c2),(400,p 0x4273166cc524baa990628f34518828c2),(92,p 0x42731664b524baa990628d2c518828c2),(215,p 0x3263165cb5249a278c628b1c318818c2),(62,p 0x63185cb5249a268c628b1c318818c2),(215,p 0x63185ca5248a268c62891c318818c2)] ?_
  decide +kernel

theorem step28768 : Forces 17 181 12 [1,3,0,0,9,0,0,0,8,0,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step53000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53001⟩, step53002⟩, True.intro⟩, step53003⟩, step53004⟩, step53005⟩, True.intro⟩, step53006⟩, True.intro⟩, step53007⟩, step53008⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11860 : Forces 17 181 11 [1,3,0,0,9,0,0,0,8,0,10,0,0,6,5,2] [] Required := by
  refine advance 13 15 ?_ step28768
  decide +kernel

theorem step11861 : Forces 17 181 11 [1,3,0,0,9,0,0,0,8,0,0,10,0,6,5,2] [] Required := by
  refine priced 10000 [(204,p 0x10a0d6216cc524caea92628f34618830c2),(41,p 0x10a0d6216cc524baa992628f34618830c2),(612,p 0x10a0d61d64c524baa990628f2c518828c2),(41,p 0x10a0d61b64c524aa688e628d2c518828c2),(326,p 0x1ad69954a52489e68c62891c318818c2),(205,p 0x2e52943c631818c6)] ?_
  decide +kernel

theorem step11862 : Forces 17 181 11 [1,3,0,0,9,0,0,0,8,0,0,0,10,6,5,2] [] Required := by
  refine priced 10000 [(2,p 0x86184c524cb2b94629344718838c2),(46,p 0x86184c524cb2a9262913c618830c2),(2,p 0x8617cc524caea9262913c618830c2),(78,p 0x8616cc524baea90628f34618830c2),(321,p 0x86164c524baa990628f34518828c2),(379,p 0x7d964b524aa688e628d2c418820c2),(81,p 0x6d964b524aa688e628b24418820c2),(308,p 0x6595cb524aa278e628b1c318818c2),(14,p 0x195ca5288a278c62891c318818c2),(43,p 0x657294a2278c63091c318818c2),(964,p 0xcae529444f18c61218c6)] ?_
  decide +kernel

theorem step11863 : Forces 17 181 11 [1,3,0,0,0,9,0,0,8,0,0,0,0,6,5,2] [10] Required := by
  refine priced 282 [(4,p 0x218616cc524cae51cc4cf34618830c2),(4,p 0x218616cc524bae51cc44f34618830c2),(12,p 0x2185d6cc524baa49cc44f34518828c2),(8,p 0x216d964b524aa641cc3cb24418820c2),(4,p 0x1b6595ca5248a239cc3491c318818c2),(2,p 0x1b657294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step11864 : Forces 17 181 11 [1,3,10,0,0,9,0,0,8,0,0,0,0,6,5,2] [] Required := by
  refine collision 1 3 13 16 13 ?_
  decide +kernel

theorem step53009 : Forces 17 181 13 [1,3,0,10,0,9,0,0,8,0,0,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30b6629265728e626394834618830c2),(4,p 0x10c30b662925d728e622394834618830c2),(12,p 0x10c2eb662925d524e622394834518828c2),(8,p 0x10b6cb25a9255320e61e294824418820c2),(4,p 0x36cb2b94a491447398314a1c318818c2),(2,p 0x36cae529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step53010 : Forces 17 181 13 [1,3,12,10,0,9,0,0,8,0,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(18,p 0x86185d354932b94731320a41051872883942),(114,p 0x86185b354932b9473131ca40e51872883942),(18,p 0x86185b314932b9473131ca40e51872883942),(246,p 0x86175b31492ea94731118a40c51862883142),(13,p 0x86175b31492ea92731118a40c51852882942),(42,p 0x85d6d92d492e990730f18a40a51852882942),(464,p 0x2175b64b524aa641cc3c52902946),(41,p 0x216db64b524aa641cc3c52902946),(5,p 0x1d6d964a5249a239cc3452902946),(36,p 0x1b6d964a5249a239cc3452902946),(5,p 0x1b6d95ca5249a239cc3452902946),(39,p 0x1b6595ca5249a239cc3452902946),(4,p 0x36cb2b94a493447398314a),(41,p 0x36cb2b94a493447398294a),(91,p 0x36cb25a9444839c294a),(5,p 0x36cb2529444839c294a),(986,p 0x36cae529444739c294a),(135,p 0x657294a2239ce)] ?_
  decide +kernel

theorem step53011 : Forces 17 181 13 [1,3,0,10,12,9,0,0,8,0,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(152,p 0x86185b314932b94730939439c834618830c2),(454,p 0x86185b31492eb94730839439c834618830c2),(152,p 0x8616d931492ea92730839439c834618830c2),(151,p 0x42db2c96a4954c839839ca24418820c2)] ?_
  decide +kernel

theorem step53012 : Forces 17 181 13 [1,3,0,10,0,9,12,0,8,0,0,0,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x86175931492e520e250622394834518828c2),(1,p 0x85d6592d492a4a0e21061e314824418820c2),(1,p 0xcae5294)] ?_
  decide +kernel

theorem step53013 : Forces 17 181 13 [1,3,0,10,0,9,0,12,8,0,0,0,0,6,5,2] [] Required := by
  refine priced 10001 [(462,p 0x86185b314918a41728e626394834618830c2),(153,p 0x8616d9314916a41524e622394834518828c2),(154,p 0x85d6592d4914a41320e61a314824418820c2),(154,p 0x85d6572d4914a41320e61a314824418820c2),(154,p 0x85b6572d4914a41320e61a314824418820c2),(154,p 0x32b94a50739c18c6),(154,p 0x6318)] ?_
  decide +kernel

theorem step53014 : Forces 17 181 13 [1,3,0,10,0,9,0,0,8,12,0,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8616cc5a862d25d524e61e39482c518828c2),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step88946 : Forces 17 181 15 [1,3,0,10,0,9,0,0,8,0,12,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629265728e626394834618830c2),(4,p 0x861418b3662925d728e622394834618830c2),(12,p 0x861398b3662925d524e622394834518828c2),(8,p 0x85b318b325a9255320e61e294824418820c2),(4,p 0x1b64c62cb94a491447398314a1c318818c2),(2,p 0x6cc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step88947 : Forces 17 181 15 [1,3,14,10,0,9,0,0,8,0,12,0,0,6,5,2] [] Required := by
  refine priced 9997 [(2,p 0x430a0c5a1314932c96731524a41051872883942),(46,p 0x430a0c5a1314932c94731320a40e51862883142),(2,p 0x430a0c59f314932b94731320a40e51862883142),(78,p 0x430a0c59b31492eb9473111ca40c51862883142),(321,p 0x430a0c59931492ea9273111ca40c51852882942),(379,p 0x10be631664b524aa641cc3c62902946),(81,p 0x85b318b325a9255320e61e2948),(308,p 0x859318b2e5a925511ce61e2948),(14,p 0x1b318c14a511447398314a),(29,p 0x6cc630529444739c294a),(754,p 0xc630529444739c294a),(224,p 0x6318294a2239ce)] ?_
  decide +kernel

theorem step88948 : Forces 17 181 15 [1,3,0,10,14,9,0,0,8,0,12,0,0,6,5,2] [] Required := by
  refine priced 10003 [(185,p 0x430a0c59b314932b94730939439c834618830c2),(371,p 0x430a0c59b31492eb94730839439c834618830c2),(185,p 0x4309cc59931492ea92730839439c834618830c2),(185,p 0x216cc62cc96a4954c839839ca24418820c2)] ?_
  decide +kernel

theorem step88949 : Forces 17 181 15 [1,3,0,10,0,9,14,0,8,0,12,0,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x4309cc59931492e520e250622394834518828c2),(1,p 0x42e98c5992d492a4a0e21061e314824418820c2),(1,p 0xc6305294)] ?_
  decide +kernel

theorem step88950 : Forces 17 181 15 [1,3,0,10,0,9,0,14,8,0,12,0,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x430a0c59b314918a41728e626394834618830c2),(555,p 0x42d98c5972d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step110585 : Forces 17 181 16 [1,3,0,10,0,9,0,0,8,14,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631265728e626394834618830c2),(4,p 0x430a0c58d62863125d728e622394834618830c2),(12,p 0x4309cc58d62863125d524e622394834518828c2),(8,p 0x216cc62c631455320e61e294824418820c2),(4,p 0x36c98c591447398314a1c318818c2),(2,p 0x36631844739c294a1c318818c2)] ?_
  decide +kernel

theorem step110586 : Forces 17 181 16 [1,3,15,10,0,9,0,0,8,14,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36631844739c294a)] ?_
  decide +kernel

theorem step110587 : Forces 17 181 16 [1,3,0,10,15,9,0,0,8,14,12,0,0,6,5,2] [] Required := by
  refine collision 3 6 8 11 34 ?_
  decide +kernel

theorem step139577 : Forces 17 181 17 [1,3,0,10,0,9,15,0,8,14,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step139578 : Forces 17 181 17 [1,3,16,10,0,9,15,0,8,14,12,0,0,6,5,2] [] Required := by
  refine collision 2 4 9 11 26 ?_
  decide +kernel

theorem step139579 : Forces 17 181 17 [1,3,0,10,16,9,15,0,8,14,12,0,0,6,5,2] [] Required := by
  refine collision 3 5 9 11 26 ?_
  decide +kernel

theorem step139580 : Forces 17 181 17 [1,3,0,10,0,9,15,16,8,14,12,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step163170 : Forces 17 181 18 [1,3,0,10,0,9,15,0,8,14,12,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step163171 : Forces 17 181 18 [1,3,17,10,0,9,15,0,8,14,12,16,0,6,5,2] [] Required := by
  refine priced 10000 [(1667,p 0x20d69321071a2948),(1666,p 0x1cd69321071a2948)] ?_
  decide +kernel

theorem step163172 : Forces 17 181 18 [1,3,0,10,17,9,15,0,8,14,12,16,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step163173 : Forces 17 181 18 [1,3,0,10,0,9,15,17,8,14,12,16,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x2139ac1e314824418820c2)] ?_
  decide +kernel

theorem step163174 : Forces 17 181 18 [1,3,0,10,0,9,15,0,8,14,12,16,17,6,5,2] [] Required := by
  refine collision 10 12 12 15 28 ?_
  decide +kernel

theorem step139581 : Forces 17 181 17 [1,3,0,10,0,9,15,0,8,14,12,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step163170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163171⟩, True.intro⟩, step163172⟩, True.intro⟩, True.intro⟩, step163173⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163174⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139582 : Forces 17 181 17 [1,3,0,10,0,9,15,0,8,14,12,0,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step110588 : Forces 17 181 16 [1,3,0,10,0,9,15,0,8,14,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step139577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139578⟩, True.intro⟩, step139579⟩, True.intro⟩, True.intro⟩, step139580⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139581⟩, step139582⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110589 : Forces 17 181 16 [1,3,0,10,0,9,0,15,8,14,12,0,0,6,5,2] [] Required := by
  refine priced 10002 [(449,p 0x2185062c6b14318918c41728e626394834618830c2),(64,p 0x10c27316318a18c49524e622394834618830c2),(320,p 0x85d318b18c51320e61e314824418820c2),(321,p 0x85b318b18c51320e61a314824418820c2)] ?_
  decide +kernel

theorem step139583 : Forces 17 181 17 [1,3,0,10,0,9,0,0,8,14,12,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5465728e626394834618830c2),(4,p 0x10a0d6106ac6b545d728e622394834618830c2),(12,p 0x10a0d60e6ac6b545d524e622394834518828c2),(8,p 0x426b5855320e61e294824418820c2),(4,p 0x1ad691447398314a1c318818c2),(2,p 0x6b5a44739c294a1c318818c2)] ?_
  decide +kernel

theorem step139584 : Forces 17 181 17 [1,3,16,10,0,9,0,0,8,14,12,15,0,6,5,2] [] Required := by
  refine collision 2 4 9 11 26 ?_
  decide +kernel

theorem step139585 : Forces 17 181 17 [1,3,0,10,16,9,0,0,8,14,12,15,0,6,5,2] [] Required := by
  refine collision 3 5 9 11 26 ?_
  decide +kernel

theorem step163175 : Forces 17 181 18 [1,3,0,10,0,9,16,0,8,14,12,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step163176 : Forces 17 181 18 [1,3,17,10,0,9,16,0,8,14,12,15,0,6,5,2] [] Required := by
  refine collision 2 4 10 12 27 ?_
  decide +kernel

theorem step163177 : Forces 17 181 18 [1,3,0,10,17,9,16,0,8,14,12,15,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 27 ?_
  decide +kernel

theorem step163178 : Forces 17 181 18 [1,3,0,10,0,9,16,17,8,14,12,15,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 41 ?_
  decide +kernel

theorem step163179 : Forces 17 181 18 [1,3,0,10,0,9,16,0,8,14,12,15,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step139586 : Forces 17 181 17 [1,3,0,10,0,9,16,0,8,14,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step163175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163176⟩, True.intro⟩, step163177⟩, True.intro⟩, True.intro⟩, step163178⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163179⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163180 : Forces 17 181 18 [1,3,0,10,0,9,0,16,8,14,12,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad51728e626394834618830c2),(4,p 0x42835841ab1ad51728e622394834618830c2),(12,p 0x42835839ab1ad51524e622394834518828c2),(8,p 0x109ad61320e61e294824418820c2),(4,p 0x6b5a447398314a1c318818c2),(2,p 0x1ad68739c294a1c318818c2)] ?_
  decide +kernel

theorem step163181 : Forces 17 181 18 [1,3,17,10,0,9,0,16,8,14,12,15,0,6,5,2] [] Required := by
  refine collision 2 4 10 12 27 ?_
  decide +kernel

theorem step163182 : Forces 17 181 18 [1,3,0,10,17,9,0,16,8,14,12,15,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 27 ?_
  decide +kernel

theorem step163183 : Forces 17 181 18 [1,3,0,10,0,9,17,16,8,14,12,15,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 41 ?_
  decide +kernel

theorem step163184 : Forces 17 181 18 [1,3,0,10,0,9,0,16,8,14,12,15,17,6,5,2] [] Required := by
  refine collision 7 10 11 14 38 ?_
  decide +kernel

theorem step139587 : Forces 17 181 17 [1,3,0,10,0,9,0,16,8,14,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step163180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163181⟩, True.intro⟩, step163182⟩, True.intro⟩, step163183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163184⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139588 : Forces 17 181 17 [1,3,0,10,0,9,0,0,8,14,12,15,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step110590 : Forces 17 181 16 [1,3,0,10,0,9,0,0,8,14,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step139583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139584⟩, True.intro⟩, step139585⟩, True.intro⟩, step139586⟩, step139587⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139588⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110591 : Forces 17 181 16 [1,3,0,10,0,9,0,0,8,14,12,0,15,6,5,2] [] Required := by
  refine collision 9 11 12 15 26 ?_
  decide +kernel

theorem step88951 : Forces 17 181 15 [1,3,0,10,0,9,0,0,8,14,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110586⟩, True.intro⟩, step110587⟩, True.intro⟩, step110588⟩, step110589⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110590⟩, step110591⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88952 : Forces 17 181 15 [1,3,0,10,0,9,0,0,8,0,12,14,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x42835839ab3262925d524e61e394834518828c2),(1,p 0x294a2239ce)] ?_
  decide +kernel

theorem step88953 : Forces 17 181 15 [1,3,0,10,0,9,0,0,8,0,12,0,14,6,5,2] [] Required := by
  refine priced 10003 [(556,p 0x21418b3662925d728e622394834618830c2),(555,p 0x1d318b2e5a9255320e61e314824418820c2)] ?_
  decide +kernel

theorem step71497 : Forces 17 181 14 [1,3,0,10,0,9,0,0,8,0,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step88946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88947⟩, True.intro⟩, step88948⟩, True.intro⟩, step88949⟩, step88950⟩, True.intro⟩, step88951⟩, True.intro⟩, step88952⟩, step88953⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53015 : Forces 17 181 13 [1,3,0,10,0,9,0,0,8,0,12,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71497
  decide +kernel

theorem step53016 : Forces 17 181 13 [1,3,0,10,0,9,0,0,8,0,0,12,0,6,5,2] [] Required := by
  refine priced 10000 [(333,p 0x8506b10b262925d524e61e394834618830c2),(667,p 0x8506b0db262925d524e61e39482c518828c2),(1000,p 0x17294a2239ce)] ?_
  decide +kernel

theorem step53017 : Forces 17 181 13 [1,3,0,10,0,9,0,0,8,0,0,0,12,6,5,2] [] Required := by
  refine priced 10002 [(625,p 0x430b662925d728e622394834618830c2),(208,p 0x3acae5a9255324e61e314824418820c2),(209,p 0x3acae5a925511ce61a314824418820c2),(208,p 0x5ca5284210)] ?_
  decide +kernel

theorem step28769 : Forces 17 181 12 [1,3,0,10,0,9,0,0,8,0,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step53009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53010⟩, True.intro⟩, step53011⟩, True.intro⟩, step53012⟩, step53013⟩, True.intro⟩, step53014⟩, step53015⟩, step53016⟩, step53017⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11865 : Forces 17 181 11 [1,3,0,10,0,9,0,0,8,0,0,0,0,6,5,2] [] Required := by
  refine advance 13 15 ?_ step28769
  decide +kernel

theorem step11866 : Forces 17 181 11 [1,3,0,0,10,9,0,0,8,0,0,0,0,6,5,2] [] Required := by
  refine priced 10004 [(333,p 0x10c30b6629265728e612728f34618830c2),(334,p 0x10c30b662925d528e612728f34618830c2),(333,p 0x7595d729492678e730b1c318818c2),(333,p 0x7595d529492678e730b1c318818c2),(334,p 0x195ca52839ce)] ?_
  decide +kernel

theorem step53018 : Forces 17 181 13 [1,3,0,0,0,9,10,0,8,0,0,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30b6629264b41c520c4cf34618830c2),(4,p 0x10c30b662925cb41c520c44f34618830c2),(12,p 0x10c2eb662925ca41c4a0c44f34518828c2),(8,p 0x10b6cb25a9254941c420c3cb24418820c2),(4,p 0x6d9657294922420e3491c318818c2),(2,p 0x6d95ca52842102c91c318818c2)] ?_
  decide +kernel

theorem step53019 : Forces 17 181 13 [1,3,12,0,0,9,10,0,8,0,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36cae52942108162108)] ?_
  decide +kernel

theorem step53020 : Forces 17 181 13 [1,3,0,12,0,9,10,0,8,0,0,0,0,6,5,2] [] Required := by
  refine priced 40 [(1,p 0x86185b31492e5a0e29062641483c618830c2),(1,p 0x8616d931492a520e25061e39482c518828c2),(3,p 0x85d6592d492a4a0e21061e314824418820c2),(2,p 0xcae5294),(1,p 0x325ad6)] ?_
  decide +kernel

theorem step53021 : Forces 17 181 13 [1,3,0,0,12,9,10,0,8,0,0,0,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x86185b31492e5a0e290612828f34618830c2),(370,p 0x6d95d529491084091c318818c2),(370,p 0x5294)] ?_
  decide +kernel

theorem step53022 : Forces 17 181 13 [1,3,0,0,0,9,10,12,8,0,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(77,p 0x86185b314918a40b51c528c4d134618830c2),(359,p 0x86185b314918a40b51c528c4cf34618830c2),(77,p 0x861859314916a40a51c528c4cf34618830c2),(128,p 0x430b6c96a48a520528e44f24418820c2),(410,p 0x216d964b52452903cb24418820c2),(205,p 0x36cae52942c91c318818c2),(103,p 0xc6302108)] ?_
  decide +kernel

end Pure17L181
