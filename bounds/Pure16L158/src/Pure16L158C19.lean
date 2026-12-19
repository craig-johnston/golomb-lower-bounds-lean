import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2409 : Forces 16 158 11 [1,3,0,0,0,0,7,0,5,0,0,0,9,6,2] [10] Required := by
  refine priced 118 [(4,p 0x7df7cc524b9683954cf34618830c2),(4,p 0x7df6cc524b94839344f34518828c2),(4,p 0x7d95cb524a9283913cb24418820c2),(2,p 0x657294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step2410 : Forces 16 158 11 [1,3,10,0,0,0,7,0,5,0,0,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0x32b94a5084206962108)] ?_
  decide +kernel

theorem step2411 : Forces 16 158 11 [1,3,0,10,0,0,7,0,5,0,0,0,9,6,2] [] Required := by
  refine priced 10001 [(145,p 0x3efbe7a925cb41cba641483c718838c2),(290,p 0x3efb65a925ca41c99e39482c518828c2),(290,p 0x3efb25a925ca41c99e39482c518828c2),(434,p 0x3ecae5a9254941c89e314824418820c2),(145,p 0x2e5294)] ?_
  decide +kernel

theorem step5803 : Forces 16 158 12 [1,3,0,0,10,0,7,0,5,0,0,0,9,6,2] [11] Required := by
  refine priced 118 [(4,p 0x3efbe62925cb41ca92628f34618830c2),(4,p 0x3efb662925ca41c990628f34518828c2),(4,p 0x3ecae5a9254941c88e628b24418820c2),(2,p 0xcae529421080c63091c318818c2)] ?_
  decide +kernel

theorem step5804 : Forces 16 158 12 [1,3,11,0,10,0,7,0,5,0,0,0,9,6,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step5805 : Forces 16 158 12 [1,3,0,11,10,0,7,0,5,0,0,0,9,6,2] [] Required := by
  refine priced 10004 [(51,p 0x1f7df3949325a0e5ca31449883c718838c2),(68,p 0x1f7db31492e5a0e4c9314398834518828c2),(627,p 0x1f7db31492e520e4c8314398834518828c2),(68,p 0x1f7d92d492e520e4c831439882c518828c2),(186,p 0x1f6572d492a520e44731439882c518828c2),(17,p 0x5ca5284210)] ?_
  decide +kernel

theorem step5806 : Forces 16 158 12 [1,3,0,0,10,11,7,0,5,0,0,0,9,6,2] [] Required := by
  refine priced 10000 [(321,p 0x1f7df3d492e5a0e29061482913c718838c2),(161,p 0x1f7db31492e520e250612828f2c518828c2),(80,p 0x1f7db31492a520e250612828f2c518828c2),(161,p 0x1f7d92d492a520e250612828f2c518828c2),(241,p 0x6d754a52499083891c318818c2),(281,p 0x657294a1084091c318818c2)] ?_
  decide +kernel

theorem step5807 : Forces 16 158 12 [1,3,0,0,10,0,7,11,5,0,0,0,9,6,2] [] Required := by
  refine priced 10000 [(667,p 0x1f7d92d4916a40b51c992628f2c518828c2),(666,p 0xfb2b96a48a52088e628b24418820c2)] ?_
  decide +kernel

theorem step5808 : Forces 16 158 12 [1,3,0,0,10,0,7,0,5,11,0,0,9,6,2] [] Required := by
  refine priced 10000 [(79,p 0x1f7cf5a87ad264b41cb9462933c718838c2),(236,p 0x1f7cf5a87ad264b41ca9462913c718838c2),(131,p 0x1f7cd5a862d25cb41c990628f2c518828c2),(630,p 0x1f64b5a85ad254941c78e628b24418820c2),(53,p 0x32b96b51321070e63091c318818c2),(52,p 0x5ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step11151 : Forces 16 158 13 [1,3,0,0,10,0,7,0,5,0,11,0,9,6,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step11152 : Forces 16 158 13 [1,3,12,0,10,0,7,0,5,0,11,0,9,6,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step11153 : Forces 16 158 13 [1,3,0,12,10,0,7,0,5,0,11,0,9,6,2] [] Required := by
  refine priced 10001 [(46,p 0xf9ec59f3d492e5a0e5ca31449883c718838c2),(737,p 0xf9ec59b31492e520e4c8314398834518828c2),(139,p 0xf98c5972d492e520e4c731439882c518828c2),(46,p 0xf98c5972d492a520e44731439882c518828c2),(46,p 0x7cc62cb96a495250722398a24418820c2)] ?_
  decide +kernel

theorem step11154 : Forces 16 158 13 [1,3,0,0,10,12,7,0,5,0,11,0,9,6,2] [] Required := by
  refine priced 98 [(2,p 0xf9ec59f35492e5a0e290612828f3c618830c2),(6,p 0xf9ec59b31492e520e250612828f34518828c2),(1,p 0x631854a52499083891c318818c2),(3,p 0x18c61529491084091c318818c2)] ?_
  decide +kernel

theorem step11155 : Forces 16 158 13 [1,3,0,0,10,0,7,12,5,0,11,0,9,6,2] [] Required := by
  refine collision 7 9 12 15 17 ?_
  decide +kernel

theorem step11156 : Forces 16 158 13 [1,3,0,0,10,0,7,0,5,12,11,0,9,6,2] [] Required := by
  refine collision 8 10 12 15 17 ?_
  decide +kernel

theorem step11157 : Forces 16 158 13 [1,3,0,0,10,0,7,0,5,0,11,12,9,6,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41ca92628f34618830c2),(4,p 0x3662925ca41c990628f34518828c2),(4,p 0x2e5a9254941c88e628b24418820c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step5809 : Forces 16 158 12 [1,3,0,0,10,0,7,0,5,0,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step11151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11152⟩, step11153⟩, True.intro⟩, step11154⟩, True.intro⟩, step11155⟩, True.intro⟩, step11156⟩, True.intro⟩, step11157⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5810 : Forces 16 158 12 [1,3,0,0,10,0,7,0,5,0,0,11,9,6,2] [] Required := by
  refine priced 9999 [(784,p 0xfb6629254a41c990628f2c518828c2),(392,p 0xcae5a9254941c88e628b24418820c2),(197,p 0xcae52924c841c78e62891c318818c2)] ?_
  decide +kernel

theorem step2412 : Forces 16 158 11 [1,3,0,0,10,0,7,0,5,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step5803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5804⟩, step5805⟩, True.intro⟩, step5806⟩, True.intro⟩, step5807⟩, True.intro⟩, step5808⟩, step5809⟩, step5810⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2413 : Forces 16 158 11 [1,3,0,0,0,10,7,0,5,0,0,0,9,6,2] [] Required := by
  refine collision 5 7 12 15 17 ?_
  decide +kernel

theorem step2414 : Forces 16 158 11 [1,3,0,0,0,0,7,10,5,0,0,0,9,6,2] [] Required := by
  refine collision 6 8 12 15 17 ?_
  decide +kernel

theorem step2415 : Forces 16 158 11 [1,3,0,0,0,0,7,0,5,10,0,0,9,6,2] [] Required := by
  refine collision 8 10 12 14 15 ?_
  decide +kernel

theorem step5811 : Forces 16 158 12 [1,3,0,0,0,0,7,0,5,0,10,0,9,6,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524b9683954cf34618830c2),(4,p 0x3e7b166cc524b94839344f34518828c2),(4,p 0x3e63165cb524a9283913cb24418820c2),(2,p 0x6318294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step5812 : Forces 16 158 12 [1,3,11,0,0,0,7,0,5,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step5813 : Forces 16 158 12 [1,3,0,11,0,0,7,0,5,0,10,0,9,6,2] [] Required := by
  refine priced 9998 [(107,p 0x1f3d8b3e7a925cb41cba641483c718838c2),(197,p 0x1f3d8b3662925cb41c9a2394834518828c2),(53,p 0x1f3d8b3662925cb41c9a239482c518828c2),(197,p 0x1f3d8b3662925ca41c9a239482c518828c2),(35,p 0x1f3d8b325a925ca41c9a239482c518828c2),(250,p 0x1f3d8b325a925ca41c99e39482c518828c2),(268,p 0x1b318b2e5a924c941c79a294824418820c2)] ?_
  decide +kernel

theorem step11158 : Forces 16 158 13 [1,3,0,0,11,0,7,0,5,0,10,0,9,6,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step11159 : Forces 16 158 13 [1,3,12,0,11,0,7,0,5,0,10,0,9,6,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step11160 : Forces 16 158 13 [1,3,0,12,11,0,7,0,5,0,10,0,9,6,2] [] Required := by
  refine priced 204 [(4,p 0xf9ec59f3d49325a0e5c931449883c718838c2),(3,p 0xf9ec59b31492e520e4c731439882c518828c2),(9,p 0xf9ec5992d492e520e4c731439882c518828c2),(2,p 0x7cc62cb96a495250722398a24418820c2),(4,p 0x6cc62cb96a49325071e318a24418820c2)] ?_
  decide +kernel

theorem step16887 : Forces 16 158 14 [1,3,0,0,11,12,7,0,5,0,10,0,9,6,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step16888 : Forces 16 158 14 [1,3,13,0,11,12,7,0,5,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step16889 : Forces 16 158 14 [1,3,0,13,11,12,7,0,5,0,10,0,9,6,2] [] Required := by
  refine priced 9997 [(181,p 0x7cf62cf9ea4972d071683094144a083c718838c2),(544,p 0x1f3d8b3262925ca41c4a0c2c518828c2),(121,p 0x1f318b2e5a9254941c4a0c2c418820c2),(211,p 0x1f318b2e5a9254941c420c24418820c2),(91,p 0x54a52442101c318818c2)] ?_
  decide +kernel

theorem step16890 : Forces 16 158 14 [1,3,0,0,11,12,7,13,5,0,10,0,9,6,2] [] Required := by
  refine priced 118 [(4,p 0x3e7b167cc5245a902d4714a30f34618830c2),(4,p 0x1f3d8b3662922d4814a38f34518828c2),(4,p 0xf98c5972d4914a40b24418820c2),(2,p 0x318c14a5091c318818c2)] ?_
  decide +kernel

theorem step16891 : Forces 16 158 14 [1,3,0,0,11,12,7,0,5,13,10,0,9,6,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step16892 : Forces 16 158 14 [1,3,0,0,11,12,7,0,5,0,10,13,9,6,2] [] Required := by
  refine collision 4 7 11 15 30 ?_
  decide +kernel

theorem step11161 : Forces 16 158 13 [1,3,0,0,11,12,7,0,5,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step16887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16888⟩, step16889⟩, True.intro⟩, True.intro⟩, True.intro⟩, step16890⟩, True.intro⟩, step16891⟩, True.intro⟩, step16892⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11162 : Forces 16 158 13 [1,3,0,0,11,0,7,12,5,0,10,0,9,6,2] [] Required := by
  refine collision 7 9 12 15 17 ?_
  decide +kernel

theorem step11163 : Forces 16 158 13 [1,3,0,0,11,0,7,0,5,12,10,0,9,6,2] [] Required := by
  refine collision 8 10 12 15 17 ?_
  decide +kernel

theorem step11164 : Forces 16 158 13 [1,3,0,0,11,0,7,0,5,0,10,12,9,6,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41ca92628f34618830c2),(4,p 0x3662925ca41c990628f34518828c2),(4,p 0x2e5a9254941c88e628b24418820c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step5814 : Forces 16 158 12 [1,3,0,0,11,0,7,0,5,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step11158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11159⟩, step11160⟩, True.intro⟩, step11161⟩, True.intro⟩, step11162⟩, True.intro⟩, step11163⟩, True.intro⟩, step11164⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11165 : Forces 16 158 13 [1,3,0,0,0,11,7,0,5,0,10,0,9,6,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step11166 : Forces 16 158 13 [1,3,12,0,0,11,7,0,5,0,10,0,9,6,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step11167 : Forces 16 158 13 [1,3,0,12,0,11,7,0,5,0,10,0,9,6,2] [] Required := by
  refine priced 204 [(4,p 0xf9ec59f3d49325a0e2d062649483c718838c2),(3,p 0xf9ec59b31492e520e25061e39482c518828c2),(9,p 0xf9ec5992d492e520e25061e39482c518828c2),(2,p 0xf98c5972d492a4a0e21061e294824418820c2),(4,p 0x6cc62cb96a49325071a294824418820c2)] ?_
  decide +kernel

theorem step16893 : Forces 16 158 14 [1,3,0,0,12,11,7,0,5,0,10,0,9,6,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step16894 : Forces 16 158 14 [1,3,13,0,12,11,7,0,5,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step16895 : Forces 16 158 14 [1,3,0,13,12,11,7,0,5,0,10,0,9,6,2] [] Required := by
  refine priced 9997 [(181,p 0x7cf62cf9ea4972d071683094144a083c718838c2),(544,p 0x1f3d8b3262925ca41c4a0c2c518828c2),(121,p 0x1f318b2e5a9254941c4a0c2c418820c2),(211,p 0x1f318b2e5a9254941c420c24418820c2),(91,p 0x54a52442101c318818c2)] ?_
  decide +kernel

theorem step16896 : Forces 16 158 14 [1,3,0,0,12,11,7,13,5,0,10,0,9,6,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step16897 : Forces 16 158 14 [1,3,0,0,12,11,7,0,5,13,10,0,9,6,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step16898 : Forces 16 158 14 [1,3,0,0,12,11,7,0,5,0,10,13,9,6,2] [] Required := by
  refine collision 4 7 11 15 30 ?_
  decide +kernel

theorem step11168 : Forces 16 158 13 [1,3,0,0,12,11,7,0,5,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step16893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16894⟩, step16895⟩, True.intro⟩, True.intro⟩, True.intro⟩, step16896⟩, True.intro⟩, step16897⟩, True.intro⟩, step16898⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11169 : Forces 16 158 13 [1,3,0,0,0,11,7,12,5,0,10,0,9,6,2] [] Required := by
  refine collision 7 9 12 15 17 ?_
  decide +kernel

theorem step11170 : Forces 16 158 13 [1,3,0,0,0,11,7,0,5,12,10,0,9,6,2] [] Required := by
  refine collision 8 10 12 15 17 ?_
  decide +kernel

theorem step11171 : Forces 16 158 13 [1,3,0,0,0,11,7,0,5,0,10,12,9,6,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41c520c4cf34618830c2),(4,p 0x3662925ca41c4a0c44f34518828c2),(4,p 0x2e5a9254941c420c3cb24418820c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step5815 : Forces 16 158 12 [1,3,0,0,0,11,7,0,5,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step11165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11166⟩, step11167⟩, step11168⟩, True.intro⟩, True.intro⟩, step11169⟩, True.intro⟩, step11170⟩, True.intro⟩, step11171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5816 : Forces 16 158 12 [1,3,0,0,0,0,7,11,5,0,10,0,9,6,2] [] Required := by
  refine priced 9999 [(392,p 0x1f3d8b365a922d4816a3954cf2c518828c2),(392,p 0x1f3d8b325a922d4816a39344f2c518828c2),(392,p 0xf98c5972d4914a4113cb24418820c2),(197,p 0x318c14a50d2c91c318818c2)] ?_
  decide +kernel

theorem step5817 : Forces 16 158 12 [1,3,0,0,0,0,7,0,5,11,10,0,9,6,2] [] Required := by
  refine priced 10008 [(50,p 0x1f3d8b1ec50f624c9683975533c718838c2),(249,p 0x1f3d8b1ec50f624b9683954cf3c718838c2),(398,p 0x1f3d8b1ac50c624b96839344f2c518828c2),(149,p 0x6cc62c990838f34b24418820c2),(348,p 0xc630990838f2c91c318818c2)] ?_
  decide +kernel

theorem step5818 : Forces 16 158 12 [1,3,0,0,0,0,7,0,5,0,10,11,9,6,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524b9683954cf34618830c2),(4,p 0x6cc524b94839344f34518828c2),(4,p 0x5cb524a9283913cb24418820c2),(2,p 0x294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step2416 : Forces 16 158 11 [1,3,0,0,0,0,7,0,5,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step5811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5812⟩, step5813⟩, step5814⟩, step5815⟩, True.intro⟩, step5816⟩, True.intro⟩, step5817⟩, True.intro⟩, step5818⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2417 : Forces 16 158 11 [1,3,0,0,0,0,7,0,5,0,0,10,9,6,2] [] Required := by
  refine priced 10003 [(109,p 0x1f7cf524c96839554f3c718838c2),(543,p 0x1f6cc524b94839344f34518828c2),(435,p 0x195cb524a9283913cb24418820c2),(109,p 0x195ca524990838f3c91c318818c2)] ?_
  decide +kernel

theorem step1083 : Forces 16 158 10 [1,3,0,0,0,0,7,0,5,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step2409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2410⟩, step2411⟩, step2412⟩, step2413⟩, True.intro⟩, step2414⟩, True.intro⟩, step2415⟩, step2416⟩, step2417⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step473 : Forces 16 158 8 [1,3,0,0,0,0,0,7,5,0,0,0,0,6,2] [] Required := by
  refine priced 10000 [(41,p 0x1f7df6cc52462905554cf34618830c2),(10,p 0x1f7df6cc52462905554cf34518828c2),(257,p 0x1f7df6cc5245a905554cf34518828c2),(83,p 0x1f7df6cc5245a905554cd34518828c2),(277,p 0x1f7df6cc5245a9055344d34518828c2),(31,p 0x1f7df64c5245a9055344d34518828c2),(10,p 0x1f7df64c5245a9055344d2c518828c2),(72,p 0x1f7db5cb5245a9055344d2c518828c2),(257,p 0x1f7db5cb5245a904d334d24418820c2),(123,p 0x1f65754a524529044d34b1c318818c2),(93,p 0x3ecae52943cd2c91c318818c2)] ?_
  decide +kernel

theorem step474 : Forces 16 158 8 [1,3,0,0,0,0,0,0,5,7,0,0,0,6,2] [] Required := by
  refine priced 10002 [(32,p 0x1f7df3d6a1eb4995d55533c718838c2),(111,p 0x1f7df3d6a1eb4995d55513c718838c2),(127,p 0x1f7df3d6a1eb4995d55513c618830c2),(111,p 0x1f7df3d6a1eb4995d554f3c618830c2),(127,p 0x1f7db316a18b4975533cd2c518828c2),(63,p 0x1f7db316a18b4955513cd2c518828c2),(112,p 0x1f7d92d6a16b4954d13cd24418820c2),(142,p 0x1f7d92d6a16b4954d13cb24418820c2),(48,p 0x1f7d72d6a16b4954cf34b24418820c2),(64,p 0x1f7d72d6a16b49544f34b24418820c2),(47,p 0x1f6d72d6a16b49544f34b24418820c2),(191,p 0x3ec96b5913cd2c91c318818c2)] ?_
  decide +kernel

theorem step1084 : Forces 16 158 10 [1,3,0,0,0,0,0,0,5,0,7,0,0,6,2] [9] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4975d54cf34618830c2),(4,p 0x1f7cf62cd98a49755344f34518828c2),(4,p 0x1f7cc62cb96a4954d13cb24418820c2),(2,p 0x1f318c14a5113cd2c91c318818c2)] ?_
  decide +kernel

theorem step1085 : Forces 16 158 10 [1,3,9,0,0,0,0,0,5,0,7,0,0,6,2] [] Required := by
  refine priced 33 [(1,p 0xfbe7b166cc524bae9a678c41862083102),(2,p 0xfbe7b1664c524baa99e68a41852082902),(1,p 0x3ec98c5972d492689e6922106),(1,p 0xd6b479a294a),(1,p 0x35ad1e318c)] ?_
  decide +kernel

theorem step1086 : Forces 16 158 10 [1,3,0,9,0,0,0,0,5,0,7,0,0,6,2] [] Required := by
  refine priced 10002 [(345,p 0xfbe7b167cc524baeaa2394834618830c2),(575,p 0xfbe7b1664b524baa99e39482c518828c2),(114,p 0xfb663165cb5249a689a294824418820c2),(115,p 0x1cd68a52889e318c)] ?_
  decide +kernel

theorem step1087 : Forces 16 158 10 [1,3,0,0,9,0,0,0,5,0,7,0,0,6,2] [] Required := by
  refine priced 10002 [(140,p 0xfbe7b166cc524bae992628f34618830c2),(94,p 0xfbe7b166cc524bae992628f34518828c2),(467,p 0xfbe7b166cc524baa990628f34518828c2),(93,p 0xfbe7b166cc524baa990628d2c518828c2),(94,p 0xfbe7b1664c524baa990628d2c518828c2),(327,p 0x3e63185ca52499e78c62891c318818c2),(47,p 0x1ad68739c18c6)] ?_
  decide +kernel

theorem step2418 : Forces 16 158 11 [1,3,0,0,0,9,0,0,5,0,7,0,0,6,2] [10] Required := by
  refine priced 118 [(4,p 0xfbe7b167cc524bae51cc4cf34618830c2),(4,p 0xfbe7b166cc524baa49cc44f34518828c2),(4,p 0xfbe63165cb524aa641cc3cb24418820c2),(2,p 0x3e6318294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step5819 : Forces 16 158 12 [1,3,10,0,0,9,0,0,5,0,7,0,0,6,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925d728e62678c41862083102),(4,p 0x7df3d8b3662925d524e62278c41852082902),(4,p 0x7df318b2e5a9255320e61e58841842082102),(2,p 0x1f318c14a5111ce7162108)] ?_
  decide +kernel

theorem step5820 : Forces 16 158 12 [1,3,10,11,0,9,0,0,5,0,7,0,0,6,2] [] Required := by
  refine priced 9998 [(175,p 0x3ef9ec59f35492eb9473131ca40e51862883142),(439,p 0x3ef9ec59931492ea9273111ca40c51852882942),(44,p 0x3ef9ec5992d492e992730f18a40a51852882942),(219,p 0xfbe7b1664b524ba649cc3c62902946),(351,p 0x1f64c62cb96a493447398314a),(88,p 0x1f318c16a5133c7398314a),(88,p 0xd6b439ce)] ?_
  decide +kernel

theorem step5821 : Forces 16 158 12 [1,3,10,0,11,9,0,0,5,0,7,0,0,6,2] [] Required := by
  refine priced 10006 [(152,p 0x3ef9ec59f354932b94730939478c41862083102),(454,p 0x3ef9ec59b31492ea92730939478c41862083102),(152,p 0x3ef9ec59931492e992730839468c41852082902),(606,p 0x1f64c62cb94a4933c73982108),(303,p 0x35ad2239ce)] ?_
  decide +kernel

theorem step11172 : Forces 16 158 13 [1,3,10,0,0,9,11,0,5,0,7,0,0,6,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e29062678c41862083102),(4,p 0x3ef9ec59b31492e520e25062278c41852082902),(4,p 0x3ef98c5972d492a4a0e21061e58841842082102),(2,p 0x7cc63052942108162108)] ?_
  decide +kernel

theorem step11173 : Forces 16 158 13 [1,3,10,12,0,9,11,0,5,0,7,0,0,6,2] [] Required := by
  refine priced 50 [(1,p 0x1f7cf62cf9ea4992d0716831320a40e51872883942),(2,p 0x1f7cf62cc98a49729071283111ca40c51852882942),(1,p 0x7df3d8b325a925c941c4a0c3c62902946),(2,p 0x7d9318b2e52924c841c314a)] ?_
  decide +kernel

theorem step11174 : Forces 16 158 13 [1,3,10,0,12,9,11,0,5,0,7,0,0,6,2] [] Required := by
  refine priced 10001 [(206,p 0x1f7cf62cf9ea4992d0716830a41488e41872083902),(309,p 0x1f7cf62cd98a497290712830941478c41852082902),(310,p 0x1f7cf62cc98a497290712830841478a41852082902),(1031,p 0x6b5a)] ?_
  decide +kernel

theorem step11175 : Forces 16 158 13 [1,3,10,0,0,9,11,12,5,0,7,0,0,6,2] [] Required := by
  refine priced 10000 [(167,p 0x1f7cf62cc98a48b5205a8e29462678c41852082902),(377,p 0xfbe7b1664c5245a9029472668a41852082902),(167,p 0xfbe731664c5245a9029472668a41852082902),(42,p 0xfbe63165cb5245a9029471e58a41842082102),(544,p 0x7df318b2e5a9229481e58841842082102),(42,p 0x7d9318b2e5a9229481a58841842082102),(42,p 0x3e6318294a162108)] ?_
  decide +kernel

theorem step11176 : Forces 16 158 13 [1,3,10,0,0,9,11,0,5,12,7,0,0,6,2] [] Required := by
  refine priced 50 [(1,p 0x1f7cf62c7b143d89325a0e2d062688e41872083902),(2,p 0x1f7cf62c631431892e520e25062278c41852082902),(1,p 0xfbe7b16318a2e4a0e25061e68a41842082102),(2,p 0xfb263164c841c6922106)] ?_
  decide +kernel

theorem step11177 : Forces 16 158 13 [1,3,10,0,0,9,11,0,5,0,7,12,0,6,2] [] Required := by
  refine priced 400 [(2,p 0x1f3dac1ed59f3d49325a0e2d062678c41862083102),(2,p 0x1f3dac1ed59b3149325a0e29062678c41862083102),(3,p 0x1f3dac1ed59b31492e520e25062678c41852082902),(23,p 0x1f3dac1ed59b31492e520e25062278c41852082902),(3,p 0x1f3dac1ed59931492e520e25062268a41852082902),(7,p 0x1f3dac1ed59931492a4a0e25061e58841842082102)] ?_
  decide +kernel

theorem step11178 : Forces 16 158 13 [1,3,10,0,0,9,11,0,5,0,7,0,12,6,2] [] Required := by
  refine collision 5 7 12 15 20 ?_
  decide +kernel

theorem step5822 : Forces 16 158 12 [1,3,10,0,0,9,11,0,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step11172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step11173⟩, step11174⟩, True.intro⟩, True.intro⟩, step11175⟩, True.intro⟩, step11176⟩, True.intro⟩, step11177⟩, step11178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5823 : Forces 16 158 12 [1,3,10,0,0,9,0,11,5,0,7,0,0,6,2] [] Required := by
  refine priced 10004 [(107,p 0x3ef9ec59d354918a41728e62678c41862083102),(107,p 0x3ef9ec599314916a41728e62678c41862083102),(428,p 0x3ef9ec599314916a41524e62668a41852082902),(214,p 0x3ef9ec599314916a41524e61e68a41852082902),(214,p 0x3ed98c5972d4914a4131ce61a58841842082102),(374,p 0x7cc63052941ce7162108)] ?_
  decide +kernel

theorem step5824 : Forces 16 158 12 [1,3,10,0,0,9,0,0,5,11,7,0,0,6,2] [] Required := by
  refine priced 9996 [(533,p 0x3ef9ec58f6287b126572ce62678e41872083902),(267,p 0xfb263164cf1ce61a48841842082102),(400,p 0xf98c6111ce7162108)] ?_
  decide +kernel

theorem step5825 : Forces 16 158 12 [1,3,10,0,0,9,0,0,5,0,7,11,0,6,2] [] Required := by
  refine priced 10004 [(146,p 0x3e7b583dab3e6a9265728e62678c41862083102),(631,p 0x3e7b583dab3662925d524e62278c41852082902),(194,p 0x3e7b583dab32629255324e61e68841842082102),(48,p 0x6b5a44739c294a),(389,p 0x39ce)] ?_
  decide +kernel

theorem step5826 : Forces 16 158 12 [1,3,10,0,0,9,0,0,5,0,7,0,11,6,2] [] Required := by
  refine priced 10 [(1,p 0x1f3d8b325a925d324e61e68a41852082902),(1,p 0x318c2e52924cf1ce61a2108)] ?_
  decide +kernel

theorem step2419 : Forces 16 158 11 [1,3,10,0,0,9,0,0,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step5819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step5820⟩, step5821⟩, True.intro⟩, step5822⟩, step5823⟩, True.intro⟩, step5824⟩, True.intro⟩, step5825⟩, step5826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2420 : Forces 16 158 11 [1,3,0,10,0,9,0,0,5,0,7,0,0,6,2] [] Required := by
  refine priced 10003 [(65,p 0x7df3d8b3e7a926d72ce62641483c718838c2),(66,p 0x7df3d8b3e7a926572ce626394834618830c2),(236,p 0x7df3d8b3662925d728e622394834618830c2),(317,p 0x7df3d8b3262925d524e61e394834518828c2),(276,p 0x7df358b2e5a9255324e61e314824418820c2),(96,p 0x7db318b2e5a924d11ce61a294824418820c2)] ?_
  decide +kernel

theorem step2421 : Forces 16 158 11 [1,3,0,0,10,9,0,0,5,0,7,0,0,6,2] [] Required := by
  refine priced 9999 [(497,p 0x7df3d8b3e62925d728e612728f34618830c2),(88,p 0x7df3d8b3662925d524e612728f34618830c2),(88,p 0x7df3d8b3262925d524e612728f34618830c2),(87,p 0x7df3d8b3262925d524e612728f34518828c2),(234,p 0x3ed98c59529492678e73091c318818c2),(59,p 0x3e6318294a2678e73091c318818c2),(58,p 0x3e6318294a2239ce1c318818c2)] ?_
  decide +kernel

theorem step5827 : Forces 16 158 12 [1,3,0,0,0,9,10,0,5,0,7,0,0,6,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x7df3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x7df318b2e5a9254941c420c3cb24418820c2),(2,p 0xf98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step11179 : Forces 16 158 13 [1,3,11,0,0,9,10,0,5,0,7,0,0,6,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e29062678c41862083102),(4,p 0x3ef9ec59b31492e520e25062278c41852082902),(4,p 0x3ef98c5972d492a4a0e21061e58841842082102),(2,p 0x7cc63052942108162108)] ?_
  decide +kernel

theorem step11180 : Forces 16 158 13 [1,3,11,12,0,9,10,0,5,0,7,0,0,6,2] [] Required := by
  refine priced 50 [(1,p 0x1f7cf62cf9ea4992d0716831320a40e51872883942),(2,p 0x1f7cf62cc98a49729071283111ca40c51852882942),(1,p 0x7df3d8b325a925c941c4a0c3c62902946),(2,p 0x7d9318b2e52924c841c314a)] ?_
  decide +kernel

theorem step11181 : Forces 16 158 13 [1,3,11,0,12,9,10,0,5,0,7,0,0,6,2] [] Required := by
  refine priced 10001 [(206,p 0x1f7cf62cf9ea4992d0716830a41488e41872083902),(309,p 0x1f7cf62cd98a497290712830941478c41852082902),(310,p 0x1f7cf62cc98a497290712830841478a41852082902),(1031,p 0x6b5a)] ?_
  decide +kernel

theorem step11182 : Forces 16 158 13 [1,3,11,0,0,9,10,12,5,0,7,0,0,6,2] [] Required := by
  refine priced 10000 [(167,p 0x1f7cf62cc98a48b5205a8e29462678c41852082902),(377,p 0xfbe7b1664c5245a9029472668a41852082902),(167,p 0xfbe731664c5245a9029472668a41852082902),(42,p 0xfbe63165cb5245a9029471e58a41842082102),(544,p 0x7df318b2e5a9229481e58841842082102),(42,p 0x7d9318b2e5a9229481a58841842082102),(42,p 0x3e6318294a162108)] ?_
  decide +kernel

theorem step11183 : Forces 16 158 13 [1,3,11,0,0,9,10,0,5,12,7,0,0,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step11184 : Forces 16 158 13 [1,3,11,0,0,9,10,0,5,0,7,12,0,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step16899 : Forces 16 158 14 [1,3,11,0,0,9,10,0,5,0,7,0,12,6,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e29062678c41862083102),(4,p 0xf9ec59b31492e520e25062278c41852082902),(4,p 0xf98c5972d492a4a0e21061e58841842082102),(2,p 0xc63052942108162108)] ?_
  decide +kernel

theorem step16900 : Forces 16 158 14 [1,3,11,13,0,9,10,0,5,0,7,0,12,6,2] [] Required := by
  refine priced 10001 [(130,p 0x7cf62cf9ea4992d0716831324a40e51872883942),(65,p 0x7cf62cf9ea4992d0716831320a40e51872883942),(454,p 0x7cf62cc98a497290712830f1ca40c51852882942),(325,p 0xf9ac5972d492a4a0e25061e3148),(195,p 0xc630b94a489420294a)] ?_
  decide +kernel

theorem step16901 : Forces 16 158 14 [1,3,11,0,13,9,10,0,5,0,7,0,12,6,2] [] Required := by
  refine priced 10001 [(135,p 0x7cf62cf9ea4992d0716830941478e41872083902),(135,p 0x7cf62cd98a4972d0714830941478c41862083102),(541,p 0x7cf62cd98a497290712830941478c41852082902),(135,p 0x64c62cb94a4894202108)] ?_
  decide +kernel

theorem step16902 : Forces 16 158 14 [1,3,11,0,0,9,10,13,5,0,7,0,12,6,2] [] Required := by
  refine collision 7 9 12 14 18 ?_
  decide +kernel

theorem step16903 : Forces 16 158 14 [1,3,11,0,0,9,10,0,5,13,7,0,12,6,2] [] Required := by
  refine collision 9 11 12 15 20 ?_
  decide +kernel

theorem step16904 : Forces 16 158 14 [1,3,11,0,0,9,10,0,5,0,7,13,12,6,2] [] Required := by
  refine collision 10 12 12 15 20 ?_
  decide +kernel

theorem step11185 : Forces 16 158 13 [1,3,11,0,0,9,10,0,5,0,7,0,12,6,2] [] Required := by
  refine splitGap ?_ step16899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16900⟩, step16901⟩, True.intro⟩, True.intro⟩, step16902⟩, True.intro⟩, step16903⟩, True.intro⟩, step16904⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5828 : Forces 16 158 12 [1,3,11,0,0,9,10,0,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step11179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step11180⟩, step11181⟩, True.intro⟩, True.intro⟩, step11182⟩, True.intro⟩, step11183⟩, True.intro⟩, step11184⟩, step11185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5829 : Forces 16 158 12 [1,3,0,11,0,9,10,0,5,0,7,0,0,6,2] [] Required := by
  refine priced 10004 [(159,p 0x3ef9ec59f3d49325a0e2d062649483c718838c2),(635,p 0x3ef9ec59931492e520e25061e39482c518828c2),(317,p 0x3ed98c5972d49264a0e21061e294824418820c2)] ?_
  decide +kernel

theorem step5830 : Forces 16 158 12 [1,3,0,0,11,9,10,0,5,0,7,0,0,6,2] [] Required := by
  refine priced 10000 [(176,p 0x3ef9ec59f3d4932620e2d061482913c718838c2),(59,p 0x3ef9ec59b31492e5a0e290612828f34618830c2),(205,p 0x3ef9ec59b31492e520e250612828f34518828c2),(117,p 0x3ef9ec59b31492e520e250610828f34518828c2),(59,p 0x3ef9ec59931492e520e250610828f34518828c2),(205,p 0x3ef9ec59931492e520e250610828f2c518828c2),(997,p 0xd6b418c6)] ?_
  decide +kernel

theorem step5831 : Forces 16 158 12 [1,3,0,0,0,9,10,11,5,0,7,0,0,6,2] [] Required := by
  refine priced 10001 [(345,p 0x3ef9ec59f314916a40b51c528c4cf34618830c2),(172,p 0x1f7cf62cc98a48b5205a8e4cf34518828c2),(173,p 0xfbe6b165cb524529044d24418820c2),(517,p 0xfbe63165cb52452903cb24418820c2)] ?_
  decide +kernel

theorem step5832 : Forces 16 158 12 [1,3,0,0,0,9,10,0,5,11,7,0,0,6,2] [] Required := by
  refine priced 294 [(1,p 0x3ef9ec58f6287b1264c41c5a0c4cf3c718838c2),(15,p 0x3ef9ec58f62863125cb41c520c4cf34618830c2),(6,p 0x3ef9ec58d62863125cb41c520c3cf2c518828c2),(2,p 0x7d9318b26420e2c924418820c2),(11,p 0x7cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step5833 : Forces 16 158 12 [1,3,0,0,0,9,10,0,5,0,7,11,0,6,2] [] Required := by
  refine priced 10005 [(22,p 0x3e7b583dab3e7a9264c41c5a0c5533c718838c2),(86,p 0x3e7b583dab3662925ca41c4a0c4cf34518828c2),(673,p 0x3e7b583dab3662925ca41c4a0c44f34518828c2),(87,p 0x3e7b583dab3662925ca41c4a0c44d2c418820c2),(43,p 0x3e7b583dab36629254a41c4a0c3cb24418820c2),(87,p 0x3e7b583dab32629254a41c4a0c3cb24418820c2)] ?_
  decide +kernel

theorem step5834 : Forces 16 158 12 [1,3,0,0,0,9,10,0,5,0,7,0,11,6,2] [] Required := by
  refine collision 5 7 12 15 19 ?_
  decide +kernel

theorem step2422 : Forces 16 158 11 [1,3,0,0,0,9,10,0,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step5827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5828⟩, step5829⟩, step5830⟩, True.intro⟩, True.intro⟩, step5831⟩, True.intro⟩, step5832⟩, True.intro⟩, step5833⟩, step5834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2423 : Forces 16 158 11 [1,3,0,0,0,9,0,10,5,0,7,0,0,6,2] [] Required := by
  refine priced 10002 [(163,p 0x7df3d8b3e62922d482e51cc4cf34618830c2),(229,p 0x7df3d8b3662922d482e51cc4cf34618830c2),(66,p 0x7df3d8b3662922d482a49cc44d34618830c2),(555,p 0x7df398b325a922d482649cc3cd2c418820c2),(33,p 0xf98c61729492239cc34924318818c2),(163,p 0x3e63182d4a1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step2424 : Forces 16 158 11 [1,3,0,0,0,9,0,0,5,10,7,0,0,6,2] [] Required := by
  refine priced 10004 [(35,p 0x7df3d8b1ec50f624cae59cc4cf3c618830c2),(563,p 0x7df3d8b1ec50c624bae51cc4cf34618830c2),(35,p 0x7df3d8b1ec50c624bae51cc3cf34618830c2),(246,p 0x1f7cc62caa641cc3cb24418820c2),(105,p 0x1f6cc62c99e39cc2c924418820c2),(88,p 0x1f318c2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step2425 : Forces 16 158 11 [1,3,0,0,0,9,0,0,5,0,7,10,0,6,2] [] Required := by
  refine priced 10000 [(28,p 0x7cf6b07b567cf524db259cc4cf34618830c2),(9,p 0x7cf6b07b567cf524cae51cc44f34518828c2),(782,p 0x7cf6b07b566cc524baa49cc44f34518828c2),(9,p 0x7cf6b07b566cc524baa49cc44d2c518828c2),(158,p 0x7cf6b07b5664c524ba649cc44b24418820c2),(9,p 0x7cf6b07b5664c524ba649cc3cb24418820c2)] ?_
  decide +kernel

theorem step5835 : Forces 16 158 12 [1,3,0,0,0,9,0,0,5,0,7,0,10,6,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524bae51cc4cf34618830c2),(4,p 0x3e7b166cc524baa49cc44f34518828c2),(4,p 0x3e63165cb524aa641cc3cb24418820c2),(2,p 0x6318294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step5836 : Forces 16 158 12 [1,3,11,0,0,9,0,0,5,0,7,0,10,6,2] [] Required := by
  refine priced 10 [(1,p 0x1f3d8b325a925d324e61e68a41852082902),(1,p 0x318c2e52924cf1ce61a2108)] ?_
  decide +kernel

theorem step5837 : Forces 16 158 12 [1,3,0,11,0,9,0,0,5,0,7,0,10,6,2] [] Required := by
  refine priced 10001 [(13,p 0x1f3d8b3e7a926572ce62641483c718838c2),(384,p 0x1f3d8b3a6a925d728e626394834618830c2),(228,p 0x1f3d8b3262925d524e61e394834518828c2),(26,p 0x1f3d8b3262925d324e61e31482c418820c2),(293,p 0x1f358b2e5a9255324e61e314824418820c2),(163,p 0x1b318b2e5a924d11ce61a294824418820c2)] ?_
  decide +kernel

theorem step5838 : Forces 16 158 12 [1,3,0,0,11,9,0,0,5,0,7,0,10,6,2] [] Required := by
  refine priced 10000 [(417,p 0x1f3d8b3a6a925d728e612728f34618830c2),(139,p 0x1f3d8b3662925d524e612728f34618830c2),(277,p 0x1f3d8b3262925d324e610728d2c518828c2),(278,p 0x18c61529492678e73091c318818c2)] ?_
  decide +kernel

theorem step11186 : Forces 16 158 13 [1,3,0,0,0,9,11,0,5,0,7,0,10,6,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step11187 : Forces 16 158 13 [1,3,12,0,0,9,11,0,5,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 12 14 16 ?_
  decide +kernel

theorem step11188 : Forces 16 158 13 [1,3,0,12,0,9,11,0,5,0,7,0,10,6,2] [] Required := by
  refine priced 10001 [(228,p 0xf9ec59f3d49325a0e2d062641483c718838c2),(57,p 0xf9ec59b31492e5a0e290622394834618830c2),(304,p 0xf9ec59931492e520e25061e394834518828c2),(343,p 0xf9ac5972d492a4a0e25061e314824418820c2),(133,p 0x6cc62cb96a49325071a294824418820c2)] ?_
  decide +kernel

theorem step11189 : Forces 16 158 13 [1,3,0,0,12,9,11,0,5,0,7,0,10,6,2] [] Required := by
  refine priced 10004 [(435,p 0xf9ec59b31492e520e250612828f34518828c2),(435,p 0xf9ec59b31492e520e250610828f34518828c2),(434,p 0x18c61729491284091c318818c2)] ?_
  decide +kernel

theorem step11190 : Forces 16 158 13 [1,3,0,0,0,9,11,12,5,0,7,0,10,6,2] [] Required := by
  refine priced 10001 [(250,p 0xf9ec59f3d4918a40b51c5a8c5533c718838c2),(250,p 0x3e7b165cb5245a9044d2c418820c2),(250,p 0x3e6b165cb52452903cd24418820c2),(417,p 0x3e63165cb52452903cb24418820c2),(166,p 0xc63052943491c318818c2)] ?_
  decide +kernel

theorem step11191 : Forces 16 158 13 [1,3,0,0,0,9,11,0,5,12,7,0,10,6,2] [] Required := by
  refine priced 9997 [(526,p 0xf9ec58f6287b1264b41c5a0c4cf3c618830c2),(1053,p 0xc6304a102c91c318818c2)] ?_
  decide +kernel

theorem step11192 : Forces 16 158 13 [1,3,0,0,0,9,11,0,5,0,7,12,10,6,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41c520c4cf34618830c2),(4,p 0x3662925ca41c4a0c44f34518828c2),(4,p 0x2e5a9254941c420c3cb24418820c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step5839 : Forces 16 158 12 [1,3,0,0,0,9,11,0,5,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step11186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11187⟩, step11188⟩, step11189⟩, True.intro⟩, True.intro⟩, step11190⟩, True.intro⟩, step11191⟩, True.intro⟩, step11192⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5840 : Forces 16 158 12 [1,3,0,0,0,9,0,11,5,0,7,0,10,6,2] [] Required := by
  refine collision 7 9 12 14 16 ?_
  decide +kernel

theorem step5841 : Forces 16 158 12 [1,3,0,0,0,9,0,0,5,11,7,0,10,6,2] [] Required := by
  refine collision 9 11 12 15 18 ?_
  decide +kernel

theorem step5842 : Forces 16 158 12 [1,3,0,0,0,9,0,0,5,0,7,11,10,6,2] [] Required := by
  refine collision 10 12 12 15 18 ?_
  decide +kernel

theorem step2426 : Forces 16 158 11 [1,3,0,0,0,9,0,0,5,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step5835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5836⟩, step5837⟩, step5838⟩, True.intro⟩, step5839⟩, step5840⟩, True.intro⟩, step5841⟩, True.intro⟩, step5842⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1088 : Forces 16 158 10 [1,3,0,0,0,9,0,0,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step2418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2419⟩, step2420⟩, step2421⟩, True.intro⟩, step2422⟩, step2423⟩, True.intro⟩, step2424⟩, True.intro⟩, step2425⟩, step2426⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure16L158
