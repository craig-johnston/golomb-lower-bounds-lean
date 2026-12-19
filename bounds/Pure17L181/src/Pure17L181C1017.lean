import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89146 : Forces 17 181 15 [1,3,0,0,12,0,9,0,8,0,10,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41ca92628f34618830c2),(4,p 0x861418b3662925cb41ca90628f34618830c2),(12,p 0x861398b3662925ca41c990628f34518828c2),(8,p 0x85b318b325a9254941c88e628b24418820c2),(4,p 0x6d9318b2e529244841c78c62891c318818c2),(2,p 0x6cc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step89147 : Forces 17 181 15 [1,3,14,0,12,0,9,0,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x366318294a1084063182108)] ?_
  decide +kernel

theorem step89148 : Forces 17 181 15 [1,3,0,14,12,0,9,0,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 9999 [(909,p 0x4309cc59931492e520e4c831439882c518828c2),(227,p 0x2164c62cb96a49325071e398a24418820c2),(455,p 0x318c14a50631818c6),(454,p 0xa528318c)] ?_
  decide +kernel

theorem step110970 : Forces 17 181 16 [1,3,0,0,12,14,9,0,8,0,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290612828f34618830c2),(4,p 0x430a0c59b31492e5a0e290610828f34618830c2),(12,p 0x4309cc59b31492e520e250610828f34518828c2),(8,p 0x216cc62cc96a495250710830b24418820c2),(4,p 0xdb263165ca52489083891c318818c2),(2,p 0x366318294a1084091c318818c2)] ?_
  decide +kernel

theorem step110971 : Forces 17 181 16 [1,3,15,0,12,14,9,0,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a5084202108)] ?_
  decide +kernel

theorem step140123 : Forces 17 181 17 [1,3,0,15,12,14,9,0,8,0,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step140124 : Forces 17 181 17 [1,3,16,15,12,14,9,0,8,0,10,0,0,6,5,2] [] Required := by
  refine collision 0 4 4 7 35 ?_
  decide +kernel

theorem step140125 : Forces 17 181 17 [1,3,0,15,12,14,9,16,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 10000 [(222,p 0x430a0c59b314918a40b51c528c3c718838c2),(667,p 0x2184e62cc98a48b520528e2c518828c2),(111,p 0x859318b2e5a9224418820c2)] ?_
  decide +kernel

theorem step140126 : Forces 17 181 17 [1,3,0,15,12,14,9,0,8,16,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step140127 : Forces 17 181 17 [1,3,0,15,12,14,9,0,8,0,10,16,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step140128 : Forces 17 181 17 [1,3,0,15,12,14,9,0,8,0,10,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step110972 : Forces 17 181 16 [1,3,0,15,12,14,9,0,8,0,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140124⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140125⟩, True.intro⟩, step140126⟩, True.intro⟩, step140127⟩, step140128⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110973 : Forces 17 181 16 [1,3,0,0,12,14,9,15,8,0,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step110974 : Forces 17 181 16 [1,3,0,0,12,14,9,0,8,15,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step140129 : Forces 17 181 17 [1,3,0,0,12,14,9,0,8,0,10,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(4,p 0x2141ac20d59b31492e5a0e290610828f34618830c2),(12,p 0x2141ac1cd59b31492e520e250610828f34518828c2),(8,p 0x84d6b0c96a495250710830b24418820c2),(4,p 0x6b5a5ca52489083891c318818c2),(2,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step163625 : Forces 17 181 18 [1,3,16,0,12,14,9,0,8,0,10,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a4992d0714830941478c41862083102),(4,p 0x10a0d6106acd98a4972d0714830841478c41862083102),(12,p 0x10a0d60e6acd98a497290712830841478c41852082902),(8,p 0x426b5864b524a92838841858841842082102),(4,p 0x35ad2e529244841c2108),(2,p 0x35ad14a5084202108)] ?_
  decide +kernel

theorem step163626 : Forces 17 181 18 [1,3,16,17,12,14,9,0,8,0,10,15,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x8506b07b5664c524b948389418420a),(1,p 0xa5284210)] ?_
  decide +kernel

theorem step163627 : Forces 17 181 18 [1,3,16,0,12,14,9,17,8,0,10,15,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step163628 : Forces 17 181 18 [1,3,16,0,12,14,9,0,8,17,10,15,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step163629 : Forces 17 181 18 [1,3,16,0,12,14,9,0,8,0,10,15,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step140130 : Forces 17 181 17 [1,3,16,0,12,14,9,0,8,0,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step163625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step163626⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163627⟩, True.intro⟩, step163628⟩, True.intro⟩, True.intro⟩, step163629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140131 : Forces 17 181 17 [1,3,0,16,12,14,9,0,8,0,10,15,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x8506b0735664c524b948389418420a2c518828c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step140132 : Forces 17 181 17 [1,3,0,0,12,14,9,16,8,0,10,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step140133 : Forces 17 181 17 [1,3,0,0,12,14,9,0,8,16,10,15,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step140134 : Forces 17 181 17 [1,3,0,0,12,14,9,0,8,0,10,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290612828f34618830c2),(4,p 0x1b31492e5a0e290610828f34618830c2),(12,p 0x1b31492e520e250610828f34518828c2),(8,p 0xc96a495250710830b24418820c2),(4,p 0x5ca52489083891c318818c2),(2,p 0x294a1084091c318818c2)] ?_
  decide +kernel

theorem step110975 : Forces 17 181 16 [1,3,0,0,12,14,9,0,8,0,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step140129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140130⟩, step140131⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140132⟩, True.intro⟩, step140133⟩, True.intro⟩, True.intro⟩, step140134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110976 : Forces 17 181 16 [1,3,0,0,12,14,9,0,8,0,10,0,15,6,5,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step89149 : Forces 17 181 15 [1,3,0,0,12,14,9,0,8,0,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110971⟩, step110972⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110973⟩, True.intro⟩, step110974⟩, True.intro⟩, step110975⟩, step110976⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89150 : Forces 17 181 15 [1,3,0,0,12,0,9,14,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 33 [(3,p 0x4309cc599314916a40a51c990628f2c518828c2),(1,p 0xeb263165ca52478c628b1c318818c2),(1,p 0x36631854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step110977 : Forces 17 181 16 [1,3,0,0,12,0,9,0,8,14,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step110978 : Forces 17 181 16 [1,3,15,0,12,0,9,0,8,14,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step140135 : Forces 17 181 17 [1,3,0,15,12,0,9,0,8,14,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step140136 : Forces 17 181 17 [1,3,16,15,12,0,9,0,8,14,10,0,0,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x42c98c59325071e398a)] ?_
  decide +kernel

theorem step163630 : Forces 17 181 18 [1,3,0,15,12,16,9,0,8,14,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step163631 : Forces 17 181 18 [1,3,17,15,12,16,9,0,8,14,10,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 32 ?_
  decide +kernel

theorem step163632 : Forces 17 181 18 [1,3,0,15,12,16,9,17,8,14,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step163633 : Forces 17 181 18 [1,3,0,15,12,16,9,0,8,14,10,17,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 27 ?_
  decide +kernel

theorem step163634 : Forces 17 181 18 [1,3,0,15,12,16,9,0,8,14,10,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step140137 : Forces 17 181 17 [1,3,0,15,12,16,9,0,8,14,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step163630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163631⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163632⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163633⟩, step163634⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140138 : Forces 17 181 17 [1,3,0,15,12,0,9,16,8,14,10,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step140139 : Forces 17 181 17 [1,3,0,15,12,0,9,0,8,14,10,16,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x42835839ab2e520e4c831439882c518828c2),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step140140 : Forces 17 181 17 [1,3,0,15,12,0,9,0,8,14,10,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step110979 : Forces 17 181 16 [1,3,0,15,12,0,9,0,8,14,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140136⟩, True.intro⟩, True.intro⟩, step140137⟩, True.intro⟩, step140138⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140139⟩, step140140⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110980 : Forces 17 181 16 [1,3,0,0,12,15,9,0,8,14,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step110981 : Forces 17 181 16 [1,3,0,0,12,0,9,15,8,14,10,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step140141 : Forces 17 181 17 [1,3,0,0,12,0,9,0,8,14,10,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step163635 : Forces 17 181 18 [1,3,16,0,12,0,9,0,8,14,10,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step163636 : Forces 17 181 18 [1,3,16,17,12,0,9,0,8,14,10,15,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x42835839ab2e520e4c73143988),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step174315 : Forces 17 181 19 [1,3,16,0,12,17,9,0,8,14,10,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad5192d0714830941478c41862083102),(4,p 0x42835841ab1ad5172d0714830841478c41862083102),(12,p 0x42835839ab1ad517290712830841478c41852082902),(8,p 0x84d6b0a92838841858841842082102),(4,p 0x6b5a44841c2108),(2,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step174316 : Forces 17 181 19 [1,3,16,18,12,17,9,0,8,14,10,15,0,6,5,2] [] Required := by
  refine collision 3 6 8 12 47 ?_
  decide +kernel

theorem step174317 : Forces 17 181 19 [1,3,16,0,12,17,9,18,8,14,10,15,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 26 ?_
  decide +kernel

theorem step174318 : Forces 17 181 19 [1,3,16,0,12,17,9,0,8,14,10,15,18,6,5,2] [] Required := by
  refine collision 4 6 12 15 29 ?_
  decide +kernel

theorem step163637 : Forces 17 181 18 [1,3,16,0,12,17,9,0,8,14,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step174315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174316⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163638 : Forces 17 181 18 [1,3,16,0,12,0,9,17,8,14,10,15,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step163639 : Forces 17 181 18 [1,3,16,0,12,0,9,0,8,14,10,15,17,6,5,2] [] Required := by
  refine collision 8 11 11 13 32 ?_
  decide +kernel

theorem step140142 : Forces 17 181 17 [1,3,16,0,12,0,9,0,8,14,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step163635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step163636⟩, True.intro⟩, step163637⟩, True.intro⟩, step163638⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140143 : Forces 17 181 17 [1,3,0,16,12,0,9,0,8,14,10,15,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x42835839ab2e520e4c831439882c518828c2),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step140144 : Forces 17 181 17 [1,3,0,0,12,16,9,0,8,14,10,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step140145 : Forces 17 181 17 [1,3,0,0,12,0,9,16,8,14,10,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step140146 : Forces 17 181 17 [1,3,0,0,12,0,9,0,8,14,10,15,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step110982 : Forces 17 181 16 [1,3,0,0,12,0,9,0,8,14,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step140141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140142⟩, step140143⟩, True.intro⟩, step140144⟩, True.intro⟩, step140145⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140146⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110983 : Forces 17 181 16 [1,3,0,0,12,0,9,0,8,14,10,0,15,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x3263164c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step89151 : Forces 17 181 15 [1,3,0,0,12,0,9,0,8,14,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110978⟩, step110979⟩, True.intro⟩, step110980⟩, True.intro⟩, step110981⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110982⟩, step110983⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110984 : Forces 17 181 16 [1,3,0,0,12,0,9,0,8,0,10,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41ca92628f34618830c2),(4,p 0x42835841ab3662925cb41ca90628f34618830c2),(12,p 0x42835839ab3662925ca41c990628f34518828c2),(8,p 0x2135ac325a9254941c88e628b24418820c2),(4,p 0x35ad2e529244841c78c62891c318818c2),(2,p 0xd6b4529421080c63091c318818c2)] ?_
  decide +kernel

theorem step110985 : Forces 17 181 16 [1,3,15,0,12,0,9,0,8,0,10,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a294a1084063182108)] ?_
  decide +kernel

theorem step110986 : Forces 17 181 16 [1,3,0,15,12,0,9,0,8,0,10,14,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x2141ac1cd59931492e520e4c831439882c518828c2),(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step110987 : Forces 17 181 16 [1,3,0,0,12,15,9,0,8,0,10,14,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step110988 : Forces 17 181 16 [1,3,0,0,12,0,9,15,8,0,10,14,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step140147 : Forces 17 181 17 [1,3,0,0,12,0,9,0,8,15,10,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step140148 : Forces 17 181 17 [1,3,16,0,12,0,9,0,8,15,10,14,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x4283583dab2e520e4c831478a41852082902),(1,p 0x1084063182108)] ?_
  decide +kernel

theorem step140149 : Forces 17 181 17 [1,3,0,16,12,0,9,0,8,15,10,14,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x42835839ab2e520e4c731439882c518828c2),(1,p 0x10840631818c6)] ?_
  decide +kernel

theorem step140150 : Forces 17 181 17 [1,3,0,0,12,16,9,0,8,15,10,14,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step140151 : Forces 17 181 17 [1,3,0,0,12,0,9,16,8,15,10,14,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step140152 : Forces 17 181 17 [1,3,0,0,12,0,9,0,8,15,10,14,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64b41ca92628f34618830c2),(4,p 0x5cb41ca90628f34618830c2),(12,p 0x5ca41c990628f34518828c2),(8,p 0x54941c88e628b24418820c2),(4,p 0x44841c78c62891c318818c2),(2,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step110989 : Forces 17 181 16 [1,3,0,0,12,0,9,0,8,15,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step140147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140148⟩, step140149⟩, True.intro⟩, step140150⟩, True.intro⟩, step140151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140152⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110990 : Forces 17 181 16 [1,3,0,0,12,0,9,0,8,0,10,14,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x36629264b41ca92628f34618830c2),(4,p 0x3662925cb41ca90628f34618830c2),(12,p 0x3662925ca41c990628f34518828c2),(8,p 0x325a9254941c88e628b24418820c2),(4,p 0x2e529244841c78c62891c318818c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step89152 : Forces 17 181 15 [1,3,0,0,12,0,9,0,8,0,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step110984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110985⟩, step110986⟩, True.intro⟩, step110987⟩, True.intro⟩, step110988⟩, True.intro⟩, step110989⟩, True.intro⟩, True.intro⟩, step110990⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89153 : Forces 17 181 15 [1,3,0,0,12,0,9,0,8,0,10,0,14,6,5,2] [] Required := by
  refine priced 9999 [(408,p 0x21418b3662925ca41c992628f34518828c2),(408,p 0x21398b3262925ca41c990628f34518828c2),(408,p 0x318c2e52924c841c78c628b1c318818c2),(205,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step71522 : Forces 17 181 14 [1,3,0,0,12,0,9,0,8,0,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89147⟩, step89148⟩, True.intro⟩, step89149⟩, True.intro⟩, step89150⟩, True.intro⟩, step89151⟩, True.intro⟩, step89152⟩, step89153⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53084 : Forces 17 181 13 [1,3,0,0,12,0,9,0,8,0,10,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71522
  decide +kernel

end Pure17L181
