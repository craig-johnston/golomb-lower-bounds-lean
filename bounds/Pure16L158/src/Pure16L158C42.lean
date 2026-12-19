import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2832 : Forces 16 158 11 [1,3,0,0,6,0,0,0,8,0,0,0,9,5,2] [10] Required := by
  refine priced 118 [(4,p 0x7df7cc524baea92628f34618830c2),(4,p 0x7df6cc524baa990628f34518828c2),(4,p 0x7d95cb524aa688e628b24418820c2),(2,p 0x657294a2278c63091c318818c2)] ?_
  decide +kernel

theorem step2833 : Forces 16 158 11 [1,3,10,0,6,0,0,0,8,0,0,0,9,5,2] [] Required := by
  refine collision 0 3 12 14 14 ?_
  decide +kernel

theorem step2834 : Forces 16 158 11 [1,3,0,10,6,0,0,0,8,0,0,0,9,5,2] [] Required := by
  refine collision 3 5 12 15 16 ?_
  decide +kernel

theorem step2835 : Forces 16 158 11 [1,3,0,0,6,10,0,0,8,0,0,0,9,5,2] [] Required := by
  refine collision 4 6 12 15 16 ?_
  decide +kernel

theorem step6394 : Forces 16 158 12 [1,3,0,0,6,0,10,0,8,0,0,0,9,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3efbe62925cb41ca92628f34618830c2),(4,p 0x3efb662925ca41c990628f34518828c2),(4,p 0x3ecae5a9254941c88e628b24418820c2),(2,p 0xcae529421080c63091c318818c2)] ?_
  decide +kernel

theorem step6395 : Forces 16 158 12 [1,3,11,0,6,0,10,0,8,0,0,0,9,5,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step6396 : Forces 16 158 12 [1,3,0,11,6,0,10,0,8,0,0,0,9,5,2] [] Required := by
  refine priced 49 [(4,p 0x1f7db31492e520e4c8314398834518828c2),(1,p 0x1f6572d492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step6397 : Forces 16 158 12 [1,3,0,0,6,11,10,0,8,0,0,0,9,5,2] [] Required := by
  refine priced 10000 [(110,p 0x1f7df3d492e5a0e29061482913c718838c2),(110,p 0x1f7df35492e5a0e290612828f3c618830c2),(55,p 0x1f7db31492e520e250612828f34618830c2),(494,p 0x1f7db31492e520e250612828f34518828c2),(220,p 0x1b5d529491284091c318818c2),(220,p 0x195d529491284091c318818c2)] ?_
  decide +kernel

theorem step6398 : Forces 16 158 12 [1,3,0,0,6,0,10,11,8,0,0,0,9,5,2] [] Required := by
  refine priced 10001 [(286,p 0x1f7db314916a40a51c992628f2c518828c2),(381,p 0x1f7d92d4916a40a51c992628f2c518828c2),(285,p 0x1f7d92d4916a40a51c990628d2c518828c2),(96,p 0xfb2b94a48a52078c628b1c318818c2),(190,p 0x6575ca52478c628b1c318818c2),(191,p 0x657294a0c63091c318818c2)] ?_
  decide +kernel

theorem step11846 : Forces 16 158 13 [1,3,0,0,6,0,10,0,8,11,0,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step11847 : Forces 16 158 13 [1,3,12,0,6,0,10,0,8,11,0,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step11848 : Forces 16 158 13 [1,3,0,12,6,0,10,0,8,11,0,0,9,5,2] [] Required := by
  refine priced 10001 [(286,p 0xfbe7ad435692e5a0e549314418834618830c2),(143,p 0xfbe6ad431692e520e4c8314398834518828c2),(142,p 0xfbe6ad42d692e520e4c831439882c518828c2),(143,p 0xfb662d42d692e520e44731439882c518828c2),(286,p 0xfb662d42d692a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step11849 : Forces 16 158 13 [1,3,0,0,6,12,10,0,8,11,0,0,9,5,2] [] Required := by
  refine priced 10004 [(667,p 0xfbe7ad431692e5a0e290612828f34618830c2),(666,p 0x1b2d6b12840b1c318818c2)] ?_
  decide +kernel

theorem step11850 : Forces 16 158 13 [1,3,0,0,6,0,10,12,8,11,0,0,9,5,2] [] Required := by
  refine priced 10002 [(541,p 0x7df356a18b48b5a0992628f2c518828c2),(360,p 0x7df316a16b48b5a0990628f2c518828c2),(180,p 0x1b5cb5a878c628b1c318818c2),(180,p 0x64b5ac78c628b1c318818c2),(271,p 0x192d6b0c63091c318818c2)] ?_
  decide +kernel

theorem step11851 : Forces 16 158 13 [1,3,0,0,6,0,10,0,8,11,12,0,9,5,2] [] Required := by
  refine priced 9997 [(256,p 0xf9ec58f6286b125cb41c992628f34618830c2),(513,p 0xf9ec58d62863125ca41c990628f2c518828c2),(513,p 0x63184c841c78c628b1c318818c2),(256,p 0x18c60842068c628b1c318818c2)] ?_
  decide +kernel

theorem step11852 : Forces 16 158 13 [1,3,0,0,6,0,10,0,8,11,0,12,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x7cd5a862d254a41c990628f2c518828c2),(834,p 0x2e5ad44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step6399 : Forces 16 158 12 [1,3,0,0,6,0,10,0,8,11,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step11846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11847⟩, step11848⟩, True.intro⟩, step11849⟩, True.intro⟩, step11850⟩, True.intro⟩, True.intro⟩, step11851⟩, step11852⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11853 : Forces 16 158 13 [1,3,0,0,6,0,10,0,8,0,11,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step11854 : Forces 16 158 13 [1,3,12,0,6,0,10,0,8,0,11,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step11855 : Forces 16 158 13 [1,3,0,12,6,0,10,0,8,0,11,0,9,5,2] [] Required := by
  refine priced 9999 [(56,p 0xf9ec59f35492e5a0e54931441883c718838c2),(509,p 0xf9ec59b31492e520e4c8314398834518828c2),(339,p 0xf9ec5992d492e520e4c831439882c518828c2),(113,p 0xf98c5972d492a4a0e44731439882c518828c2),(56,p 0x14a508420318c)] ?_
  decide +kernel

theorem step11856 : Forces 16 158 13 [1,3,0,0,6,12,10,0,8,0,11,0,9,5,2] [] Required := by
  refine priced 49 [(1,p 0xf9ec59f35492e5a0e290612828f3c618830c2),(3,p 0xf9ec59b31492e520e250612828f34518828c2),(1,p 0x18c61529491284091c318818c2),(1,p 0x18c61529491084091c318818c2)] ?_
  decide +kernel

theorem step11857 : Forces 16 158 13 [1,3,0,0,6,0,10,12,8,0,11,0,9,5,2] [] Required := by
  refine priced 10005 [(163,p 0xf9ec59f354916a40b51c992628f2c518828c2),(406,p 0xf9ec5992d4916a40b51c992628f2c518828c2),(244,p 0xf9ec5992d4916a40a51c990628f2c518828c2),(163,p 0xf9ec5992d4916a40a51c990628d2c518828c2),(203,p 0x63185ca52478c628b1c318818c2),(203,p 0x18c60a528318c1c318818c2)] ?_
  decide +kernel

theorem step11858 : Forces 16 158 13 [1,3,0,0,6,0,10,0,8,12,11,0,9,5,2] [] Required := by
  refine priced 9997 [(256,p 0xf9ec58f6286b125cb41c992628f34618830c2),(513,p 0xf9ec58d62863125ca41c990628f2c518828c2),(513,p 0x63184c841c78c628b1c318818c2),(256,p 0x18c60842068c628b1c318818c2)] ?_
  decide +kernel

theorem step11859 : Forces 16 158 13 [1,3,0,0,6,0,10,0,8,0,11,12,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41ca92628f34618830c2),(4,p 0x3662925ca41c990628f34518828c2),(4,p 0x2e5a9254941c88e628b24418820c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step6400 : Forces 16 158 12 [1,3,0,0,6,0,10,0,8,0,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step11853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11854⟩, step11855⟩, True.intro⟩, step11856⟩, True.intro⟩, step11857⟩, True.intro⟩, step11858⟩, True.intro⟩, step11859⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6401 : Forces 16 158 12 [1,3,0,0,6,0,10,0,8,0,0,11,9,5,2] [] Required := by
  refine priced 10001 [(690,p 0xfb662925ca41c990628f34518828c2),(344,p 0xcae5a9254941c88e628b24418820c2),(345,p 0xcae52924c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step2836 : Forces 16 158 11 [1,3,0,0,6,0,10,0,8,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step6394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6395⟩, step6396⟩, True.intro⟩, step6397⟩, True.intro⟩, step6398⟩, True.intro⟩, step6399⟩, step6400⟩, step6401⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2837 : Forces 16 158 11 [1,3,0,0,6,0,0,10,8,0,0,0,9,5,2] [] Required := by
  refine priced 9999 [(148,p 0x3efbe729231482ea94629134618830c2),(148,p 0x3efb662922d482aa92628f34618830c2),(593,p 0x3efb25a922d482a990628d2c518828c2),(74,p 0x36bae529229482678c628b1c318818c2),(74,p 0x1b5d729492268c628b1c318818c2),(148,p 0x1b5d529491e68c628b1c318818c2),(74,p 0x195d529491e68c62891c318818c2)] ?_
  decide +kernel

theorem step6402 : Forces 16 158 12 [1,3,0,0,6,0,0,0,8,10,0,0,9,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb50c5a4baea92628f34618830c2),(4,p 0x3ef9ab50c5a4baa990628f34518828c2),(4,p 0x3ec96b50b5a4aa688e628b24418820c2),(2,p 0x192d6b2278c63091c318818c2)] ?_
  decide +kernel

theorem step6403 : Forces 16 158 12 [1,3,11,0,6,0,0,0,8,10,0,0,9,5,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step6404 : Forces 16 158 12 [1,3,0,11,6,0,0,0,8,10,0,0,9,5,2] [] Required := by
  refine priced 10003 [(117,p 0x1f7cf5a862d25d7549314398834618830c2),(702,p 0x1f7cd5a862d25d54c8314398834518828c2),(117,p 0x1f64b5a85ad25554c831439882c518828c2),(117,p 0x192d6b2689a318a1c318818c2),(58,p 0x64b5ac89e318c1c318818c2)] ?_
  decide +kernel

theorem step6405 : Forces 16 158 12 [1,3,0,0,6,11,0,0,8,10,0,0,9,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1f7cf5a862d25d728e612728f34618830c2),(666,p 0x1b2d6b2678e730b1c318818c2)] ?_
  decide +kernel

theorem step11860 : Forces 16 158 13 [1,3,0,0,6,0,11,0,8,10,0,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step11861 : Forces 16 158 13 [1,3,12,0,6,0,11,0,8,10,0,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step11862 : Forces 16 158 13 [1,3,0,12,6,0,11,0,8,10,0,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step11863 : Forces 16 158 13 [1,3,0,0,6,12,11,0,8,10,0,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step11864 : Forces 16 158 13 [1,3,0,0,6,0,11,12,8,10,0,0,9,5,2] [] Required := by
  refine priced 10002 [(541,p 0x7df356a18b48b5a0992628f2c518828c2),(360,p 0x7df316a16b48b5a0990628f2c518828c2),(180,p 0x1b5cb5a878c628b1c318818c2),(180,p 0x64b5ac78c628b1c318818c2),(271,p 0x192d6b0c63091c318818c2)] ?_
  decide +kernel

theorem step11865 : Forces 16 158 13 [1,3,0,0,6,0,11,0,8,10,12,0,9,5,2] [] Required := by
  refine priced 9997 [(256,p 0xf9ec58f6286b125cb41c992628f34618830c2),(513,p 0xf9ec58d62863125ca41c990628f2c518828c2),(513,p 0x63184c841c78c628b1c318818c2),(256,p 0x18c60842068c628b1c318818c2)] ?_
  decide +kernel

theorem step11866 : Forces 16 158 13 [1,3,0,0,6,0,11,0,8,10,0,12,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x7cd5a862d254a41c990628f2c518828c2),(834,p 0x2e5ad44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step6406 : Forces 16 158 12 [1,3,0,0,6,0,11,0,8,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step11860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11861⟩, step11862⟩, True.intro⟩, step11863⟩, True.intro⟩, step11864⟩, True.intro⟩, True.intro⟩, step11865⟩, step11866⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6407 : Forces 16 158 12 [1,3,0,0,6,0,0,11,8,10,0,0,9,5,2] [] Required := by
  refine priced 10000 [(179,p 0x1f7cf5a87ad231682ea94629134618830c2),(178,p 0x1f7cd5a862d22d682a992628f34518828c2),(179,p 0x1f7cd5a862d22d682a990628f34518828c2),(178,p 0x1f7cd5a862d22d682a990628f2c518828c2),(179,p 0x1b2d6b2268c628b1c318818c2),(714,p 0x192d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step6408 : Forces 16 158 12 [1,3,0,0,6,0,0,0,8,10,11,0,9,5,2] [] Required := by
  refine priced 9999 [(76,p 0x1f3d8b1ec50f624caea92628f34618830c2),(306,p 0x1f3d8b1ec50c624baea92628f34618830c2),(381,p 0x1f3d8b1ac50c624baa990628f34518828c2),(306,p 0xc6309a268c628b1c318818c2),(229,p 0x318c2278c63091c318818c2)] ?_
  decide +kernel

theorem step6409 : Forces 16 158 12 [1,3,0,0,6,0,0,0,8,10,0,11,9,5,2] [] Required := by
  refine priced 9996 [(40,p 0xf9cb50c5a4baaa92628f34618830c2),(648,p 0xf9ab50c5a4baa990628f34518828c2),(162,p 0x64b5a8aa678e628d24418820c2),(81,p 0x64b5a8aa678e628b1c318818c2),(526,p 0x64b5a89a278c628b1c318818c2),(81,p 0xb5ac9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step2838 : Forces 16 158 11 [1,3,0,0,6,0,0,0,8,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step6402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6403⟩, step6404⟩, True.intro⟩, step6405⟩, step6406⟩, step6407⟩, True.intro⟩, True.intro⟩, step6408⟩, step6409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6410 : Forces 16 158 12 [1,3,0,0,6,0,0,0,8,0,10,0,9,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524baea92628f34618830c2),(4,p 0x3e7b166cc524baa990628f34518828c2),(4,p 0x3e63165cb524aa688e628b24418820c2),(2,p 0x6318294a2278c63091c318818c2)] ?_
  decide +kernel

theorem step6411 : Forces 16 158 12 [1,3,11,0,6,0,0,0,8,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step6412 : Forces 16 158 12 [1,3,0,11,6,0,0,0,8,0,10,0,9,5,2] [] Required := by
  refine priced 10001 [(147,p 0x1f3d8b3e62925d7549314398834618830c2),(73,p 0x1f3d8b3662925d7549314398834618830c2),(586,p 0x1f3d8b3662925d54c8314398834518828c2),(73,p 0x1f3d8b3262925d54c8314398834518828c2),(110,p 0x18c6172d492a99e318a2c418820c2)] ?_
  decide +kernel

theorem step6413 : Forces 16 158 12 [1,3,0,0,6,11,0,0,8,0,10,0,9,5,2] [] Required := by
  refine priced 98 [(2,p 0x1f3d8b3e6a925d728e612728f34618830c2),(1,p 0x1f3d8b3662925d524e612728f34618830c2),(3,p 0x1f3d8b3662925d524e612728f34518828c2),(2,p 0x1f3d8b3662925d524e610728f34518828c2),(4,p 0x18c61529492678e73091c318818c2)] ?_
  decide +kernel

theorem step11867 : Forces 16 158 13 [1,3,0,0,6,0,11,0,8,0,10,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step11868 : Forces 16 158 13 [1,3,12,0,6,0,11,0,8,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step11869 : Forces 16 158 13 [1,3,0,12,6,0,11,0,8,0,10,0,9,5,2] [] Required := by
  refine priced 9999 [(56,p 0xf9ec59f35492e5a0e54931441883c718838c2),(509,p 0xf9ec59b31492e520e4c8314398834518828c2),(339,p 0xf9ec5992d492e520e4c831439882c518828c2),(113,p 0xf98c5972d492a4a0e44731439882c518828c2),(56,p 0x14a508420318c)] ?_
  decide +kernel

theorem step11870 : Forces 16 158 13 [1,3,0,0,6,12,11,0,8,0,10,0,9,5,2] [] Required := by
  refine priced 49 [(1,p 0xf9ec59f35492e5a0e290612828f3c618830c2),(3,p 0xf9ec59b31492e520e250612828f34518828c2),(1,p 0x18c61529491284091c318818c2),(1,p 0x18c61529491084091c318818c2)] ?_
  decide +kernel

theorem step11871 : Forces 16 158 13 [1,3,0,0,6,0,11,12,8,0,10,0,9,5,2] [] Required := by
  refine priced 10005 [(163,p 0xf9ec59f354916a40b51c992628f2c518828c2),(406,p 0xf9ec5992d4916a40b51c992628f2c518828c2),(244,p 0xf9ec5992d4916a40a51c990628f2c518828c2),(163,p 0xf9ec5992d4916a40a51c990628d2c518828c2),(203,p 0x63185ca52478c628b1c318818c2),(203,p 0x18c60a528318c1c318818c2)] ?_
  decide +kernel

theorem step11872 : Forces 16 158 13 [1,3,0,0,6,0,11,0,8,12,10,0,9,5,2] [] Required := by
  refine priced 9997 [(256,p 0xf9ec58f6286b125cb41c992628f34618830c2),(513,p 0xf9ec58d62863125ca41c990628f2c518828c2),(513,p 0x63184c841c78c628b1c318818c2),(256,p 0x18c60842068c628b1c318818c2)] ?_
  decide +kernel

theorem step11873 : Forces 16 158 13 [1,3,0,0,6,0,11,0,8,0,10,12,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41ca92628f34618830c2),(4,p 0x3662925ca41c990628f34518828c2),(4,p 0x2e5a9254941c88e628b24418820c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step6414 : Forces 16 158 12 [1,3,0,0,6,0,11,0,8,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step11867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11868⟩, step11869⟩, True.intro⟩, step11870⟩, True.intro⟩, step11871⟩, True.intro⟩, step11872⟩, True.intro⟩, step11873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6415 : Forces 16 158 12 [1,3,0,0,6,0,0,11,8,0,10,0,9,5,2] [] Required := by
  refine priced 73 [(1,p 0x1f3d8b3662922d482ea92628f34618830c2),(1,p 0x1f3d8b3662922d482e992628f34518828c2),(1,p 0x1f3d8b3262922d482a992628d2c518828c2),(3,p 0x1f3d8b3262922d482a990628d2c518828c2),(1,p 0x1f3d8b325a922d482a990628d2c518828c2),(2,p 0x18c61729491e68c628b1c318818c2)] ?_
  decide +kernel

theorem step6416 : Forces 16 158 12 [1,3,0,0,6,0,0,0,8,11,10,0,9,5,2] [] Required := by
  refine priced 9999 [(76,p 0x1f3d8b1ec50f624caea92628f34618830c2),(306,p 0x1f3d8b1ec50c624baea92628f34618830c2),(381,p 0x1f3d8b1ac50c624baa990628f34518828c2),(306,p 0xc6309a268c628b1c318818c2),(229,p 0x318c2278c63091c318818c2)] ?_
  decide +kernel

theorem step6417 : Forces 16 158 12 [1,3,0,0,6,0,0,0,8,0,10,11,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524baea92628f34618830c2),(4,p 0x6cc524baa990628f34518828c2),(4,p 0x5cb524aa688e628b24418820c2),(2,p 0x294a2278c63091c318818c2)] ?_
  decide +kernel

theorem step2839 : Forces 16 158 11 [1,3,0,0,6,0,0,0,8,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step6410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6411⟩, step6412⟩, True.intro⟩, step6413⟩, step6414⟩, step6415⟩, True.intro⟩, step6416⟩, True.intro⟩, step6417⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2840 : Forces 16 158 11 [1,3,0,0,6,0,0,0,8,0,0,10,9,5,2] [] Required := by
  refine priced 10002 [(821,p 0x1f6cc524baa990628f34518828c2),(75,p 0x195cb524aa688e628b24418820c2),(74,p 0x195cb524aa678e628b1c318818c2),(149,p 0x1754a5249a278e628b1c318818c2),(75,p 0x1754a5249a278c628b1c318818c2),(149,p 0x5d529492679a318a1c318818c2)] ?_
  decide +kernel

theorem step1258 : Forces 16 158 10 [1,3,0,0,6,0,0,0,8,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step2832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2833⟩, step2834⟩, True.intro⟩, step2835⟩, step2836⟩, step2837⟩, True.intro⟩, step2838⟩, step2839⟩, step2840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1259 : Forces 16 158 10 [1,3,0,0,6,0,0,0,0,8,0,0,0,5,2] [9] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a32baea92628f34618830c2),(4,p 0x1f7df356a32baa990628f34518828c2),(4,p 0x1f7d92d6a2eaa688e628b24418820c2),(2,p 0x1f64b5ac9a278c63091c318818c2)] ?_
  decide +kernel

theorem step1260 : Forces 16 158 10 [1,3,9,0,6,0,0,0,0,8,0,0,0,5,2] [] Required := by
  refine priced 10000 [(294,p 0xfbef9eb5195d754931478c41862083102),(147,p 0xfbee98b5195d544831468a41852082902),(221,p 0xfbed98b51755544831468a41852082902),(220,p 0xfbed98b51755344731468a41852082902),(74,p 0xfbec98b51755344731468a41852082902),(220,p 0xfb2b96b51544f3463142108),(1103,p 0x6d92d6b2689e318c)] ?_
  decide +kernel

theorem step1261 : Forces 16 158 10 [1,3,0,9,6,0,0,0,0,8,0,0,0,5,2] [] Required := by
  refine priced 10003 [(228,p 0xfbef9eb5195d7549314398834618830c2),(589,p 0xfbef9ab5195d54c8314398834518828c2),(20,p 0xfbeb96b51755544731431882c518828c2),(114,p 0xfbeb96b51555344731431882c518828c2),(19,p 0xfb2b96b51555344731431882c518828c2)] ?_
  decide +kernel

theorem step1262 : Forces 16 158 10 [1,3,0,0,6,9,0,0,0,8,0,0,0,5,2] [] Required := by
  refine priced 9999 [(485,p 0xfbef9eb5195d728e612728f34618830c2),(242,p 0xfbef9ab5195d528e612728f34618830c2),(121,p 0x3ef98b5954d11ce60e728b1c318818c2),(304,p 0x7d92d6b2688e73891c318818c2),(121,p 0x1b318c264210)] ?_
  decide +kernel

theorem step2841 : Forces 16 158 11 [1,3,0,0,6,0,9,0,0,8,0,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbef9eb5195cb41ca92628f34618830c2),(4,p 0xfbef9ab5195ca41c990628f34518828c2),(4,p 0xfbec96b51754941c88e628b24418820c2),(2,p 0x3ec96b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step6418 : Forces 16 158 12 [1,3,10,0,6,0,9,0,0,8,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8cae5a0e54931478c41862083102),(4,p 0x7df7cd5a8cae520e4c831478c41852082902),(4,p 0x7df64b5a8baa4a0e44731458841842082102),(2,p 0x1f64b5ac99084063182108)] ?_
  decide +kernel

theorem step6419 : Forces 16 158 12 [1,3,10,11,6,0,9,0,0,8,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x3efbe7ad46572d072a498a1cc40c61863083182),(4,p 0xfbef9ab5195ca41c99062873103186),(4,p 0x3efb25ad45d5250722398a),(2,p 0xfb25ad64c8420318c)] ?_
  decide +kernel

theorem step6420 : Forces 16 158 12 [1,3,10,0,6,11,9,0,0,8,0,0,0,5,2] [] Required := by
  refine priced 10003 [(116,p 0x3efbe7ad46572d0714830a41488e41872083902),(465,p 0x3efbe7ad46572d0714830941478c41862083102),(117,p 0x3efbe72d4657290714830941478c41862083102),(465,p 0xfb25ad64c84202108),(349,p 0x1b318c264210)] ?_
  decide +kernel

theorem step6421 : Forces 16 158 12 [1,3,10,0,6,0,9,11,0,8,0,0,0,5,2] [] Required := by
  refine priced 10004 [(323,p 0x3efbe7ad464b4a05a4e54931478c41862083102),(322,p 0x3efba62d45cb4a0524e44831468a41852082902),(323,p 0x3efb662d45ca4a0524e44831468a41852082902),(322,p 0x3ac96b5894a4318c),(645,p 0x36c96b5894a4318c)] ?_
  decide +kernel

theorem step11874 : Forces 16 158 13 [1,3,10,0,6,0,9,0,11,8,0,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad431692e5a0e54931478c41862083102),(4,p 0x3efbe6ad431692e520e4c831478c41852082902),(4,p 0x3efb25ad42d692a4a0e44731458841842082102),(2,p 0x7d92d6b1084063182108)] ?_
  decide +kernel

theorem step11875 : Forces 16 158 13 [1,3,10,12,6,0,9,0,11,8,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x7df7cd5a862d25ca41c99062873103186),(4,p 0x1f7d92d6a16b495250722398a),(2,p 0x3ec96b588420318c)] ?_
  decide +kernel

theorem step11876 : Forces 16 158 13 [1,3,10,0,6,12,9,0,11,8,0,0,0,5,2] [] Required := by
  refine priced 10004 [(114,p 0x1f7df3d6a18b4972d0714830a41488e41872083902),(454,p 0x1f7df3d6a18b4972d0714830941478c41862083102),(114,p 0x1f7df356a18b4972d0714830941478c41862083102),(113,p 0xfb25ad64c841c2108),(569,p 0x3ec96b5884202108)] ?_
  decide +kernel

theorem step11877 : Forces 16 158 13 [1,3,10,0,6,0,9,12,11,8,0,0,0,5,2] [] Required := by
  refine priced 10004 [(364,p 0x1f7df3d6a1ab48c5a05ace54a31478c41862083102),(545,p 0x7df64c5a85ad244831468a41852082902),(182,p 0x3ecae5ad43463142108),(182,p 0xfb25ad63463142108),(909,p 0xdb25ad6)] ?_
  decide +kernel

theorem step11878 : Forces 16 158 13 [1,3,10,0,6,0,9,0,11,8,12,0,0,5,2] [] Required := by
  refine priced 50 [(1,p 0x1f7cf62c7b143589325a0e54931478c41862083102),(2,p 0x1f7cf62c7b1431892e5a0e54931478c41862083102),(1,p 0xfbe6b16318a2e520e44731468a41852082902),(2,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step21799 : Forces 16 158 16 [1,3,10,0,6,0,9,0,11,8,0,12,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad431692e5a0e54931478c41862083102),(4,p 0x1f3dac3e6ad431692e520e4c831478c41852082902),(4,p 0x1f3dac325ad42d692a4a0e44731458841842082102),(2,p 0x7b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step21800 : Forces 16 158 16 [1,3,10,15,6,0,9,0,11,8,0,12,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x3e7b587cd5a862d25ca41c99062873103186),(4,p 0xf9ed6192d6a16b495250722398a),(2,p 0x3dad16b588420318c)] ?_
  decide +kernel

theorem step21801 : Forces 16 158 16 [1,3,10,0,6,15,9,0,11,8,0,12,0,5,2] [] Required := by
  refine priced 17 [(1,p 0xf9ed61f3d6a1ab4992d0714830a41488e41872083902),(1,p 0x1ad68b5ac4210)] ?_
  decide +kernel

theorem step21802 : Forces 16 158 16 [1,3,10,0,6,0,9,15,11,8,0,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x3e7b586cc5a862d244831468a41852082902),(2,p 0x1ad68b5ac318c)] ?_
  decide +kernel

theorem step21803 : Forces 16 158 16 [1,3,10,0,6,0,9,0,11,8,15,12,0,5,2] [] Required := by
  refine priced 10001 [(270,p 0xf9ed60f6ac7b543da932620e54a31488e41872083902),(271,p 0x7cf6b07b5635aa2e520e4c831478c41852082902),(270,p 0x7cf6b07b5635aa2e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step23687 : Forces 16 158 17 [1,3,10,0,6,0,9,0,11,8,0,12,15,5,2] [16] Required := by
  refine priced 118 [(4,p 0x3e7ad431692e5a0e54931478c41862083102),(4,p 0x3e6ad431692e520e4c831478c41852082902),(4,p 0x325ad42d692a4a0e44731458841842082102),(2,p 0x2d6b1084063182108)] ?_
  decide +kernel

theorem step23688 : Forces 16 158 17 [1,3,10,16,6,0,9,0,11,8,0,12,15,5,2] [] Required := by
  refine collision 3 5 12 15 22 ?_
  decide +kernel

theorem step23689 : Forces 16 158 17 [1,3,10,0,6,16,9,0,11,8,0,12,15,5,2] [] Required := by
  refine collision 4 6 12 15 22 ?_
  decide +kernel

theorem step23690 : Forces 16 158 17 [1,3,10,0,6,0,9,16,11,8,0,12,15,5,2] [] Required := by
  refine collision 7 9 11 13 27 ?_
  decide +kernel

theorem step23691 : Forces 16 158 17 [1,3,10,0,6,0,9,0,11,8,16,12,15,5,2] [] Required := by
  refine priced 9 [(1,p 0x2e520e44831468a41852082902)] ?_
  decide +kernel

theorem step21804 : Forces 16 158 16 [1,3,10,0,6,0,9,0,11,8,0,12,15,5,2] [] Required := by
  refine splitGap ?_ step23687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23688⟩, True.intro⟩, step23689⟩, True.intro⟩, step23690⟩, True.intro⟩, True.intro⟩, step23691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19849 : Forces 16 158 15 [1,3,10,0,6,0,9,0,11,8,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step21799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21800⟩, True.intro⟩, step21801⟩, True.intro⟩, step21802⟩, True.intro⟩, True.intro⟩, step21803⟩, True.intro⟩, step21804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17201 : Forces 16 158 14 [1,3,10,0,6,0,9,0,11,8,0,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step19849
  decide +kernel

theorem step11879 : Forces 16 158 13 [1,3,10,0,6,0,9,0,11,8,0,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step17201
  decide +kernel

theorem step11880 : Forces 16 158 13 [1,3,10,0,6,0,9,0,11,8,0,0,12,5,2] [] Required := by
  refine collision 8 10 12 15 19 ?_
  decide +kernel

theorem step6422 : Forces 16 158 12 [1,3,10,0,6,0,9,0,11,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step11874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step11875⟩, True.intro⟩, step11876⟩, True.intro⟩, step11877⟩, True.intro⟩, True.intro⟩, step11878⟩, step11879⟩, step11880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6423 : Forces 16 158 12 [1,3,10,0,6,0,9,0,0,8,11,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3ef9ec58f628cae5a0e4c931478c41862083102),(1,p 0x35ad264210)] ?_
  decide +kernel

theorem step11881 : Forces 16 158 13 [1,3,10,0,6,0,9,0,0,8,0,11,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3e7b587cf5a8cae5a0e54931478c41862083102),(4,p 0x3e7b587cd5a8cae520e4c831478c41852082902),(4,p 0x3e7b5864b5a8baa4a0e44731458841842082102),(2,p 0x1ed68b5ac99084063182108)] ?_
  decide +kernel

theorem step11882 : Forces 16 158 13 [1,3,10,12,6,0,9,0,0,8,0,11,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad46572d072a498a1cc40c61863083182),(4,p 0x7cf6b0f9ab5195ca41c99062873103186),(4,p 0x1f3dac325ad45d5250722398a),(2,p 0xf6b45ad64c8420318c)] ?_
  decide +kernel

theorem step11883 : Forces 16 158 13 [1,3,10,0,6,12,9,0,0,8,0,11,0,5,2] [] Required := by
  refine priced 9998 [(481,p 0x1f3dac3e7ad46d92d0714830a41488e41872083902),(54,p 0x1f3dac3e7ad4657290714830941478e41872083902),(26,p 0x1f3dac3662d45d5290710830841468a41852082902),(722,p 0x7cd6b0b96b51544841c2108),(27,p 0xd6b44a52)] ?_
  decide +kernel

theorem step11884 : Forces 16 158 13 [1,3,10,0,6,0,9,12,0,8,0,11,0,5,2] [] Required := by
  refine priced 80 [(2,p 0x1f3dac3e7ad464b4a05a4e54931478c41862083102),(1,p 0x1f3dac3e6ad464b4a0524e4c831468a41852082902),(1,p 0x1f3dac3e62d45ca4a0524e44831468a41852082902),(4,p 0x1f3dac3662d45ca4a0524e44831468a41852082902),(9,p 0x35ad16b5894a4318c)] ?_
  decide +kernel

theorem step21805 : Forces 16 158 16 [1,3,10,0,6,0,9,0,12,8,0,11,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad431692e5a0e54931478c41862083102),(4,p 0x1f3dac3e6ad431692e520e4c831478c41852082902),(4,p 0x1f3dac325ad42d692a4a0e44731458841842082102),(2,p 0x7b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step21806 : Forces 16 158 16 [1,3,10,15,6,0,9,0,12,8,0,11,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x3e7b587cd5a862d25ca41c99062873103186),(4,p 0xf9ed6192d6a16b495250722398a),(2,p 0x3dad16b588420318c)] ?_
  decide +kernel

theorem step21807 : Forces 16 158 16 [1,3,10,0,6,15,9,0,12,8,0,11,0,5,2] [] Required := by
  refine priced 5000 [(263,p 0xf9ed61f3d6a1cb4992d0714830a41478e41872083902),(88,p 0xf9ed61b316a16b495290710830841468a41852082902),(351,p 0xd6b44210)] ?_
  decide +kernel

theorem step21808 : Forces 16 158 16 [1,3,10,0,6,0,9,15,12,8,0,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x3e7b586cc5a862d244831468a41852082902),(2,p 0x1ad68b5ac318c)] ?_
  decide +kernel

theorem step21809 : Forces 16 158 16 [1,3,10,0,6,0,9,0,12,8,15,11,0,5,2] [] Required := by
  refine priced 10001 [(270,p 0xf9ed60f6ac7b543da932620e54a31488e41872083902),(271,p 0x7cf6b07b5635aa2e520e4c831478c41852082902),(270,p 0x7cf6b07b5635aa2e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step21810 : Forces 16 158 16 [1,3,10,0,6,0,9,0,12,8,0,11,15,5,2] [] Required := by
  refine collision 8 10 12 14 20 ?_
  decide +kernel

theorem step19850 : Forces 16 158 15 [1,3,10,0,6,0,9,0,12,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step21805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21806⟩, True.intro⟩, step21807⟩, True.intro⟩, step21808⟩, True.intro⟩, True.intro⟩, step21809⟩, True.intro⟩, step21810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17202 : Forces 16 158 14 [1,3,10,0,6,0,9,0,12,8,0,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step19850
  decide +kernel

theorem step11885 : Forces 16 158 13 [1,3,10,0,6,0,9,0,12,8,0,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step17202
  decide +kernel

theorem step11886 : Forces 16 158 13 [1,3,10,0,6,0,9,0,0,8,12,11,0,5,2] [] Required := by
  refine priced 10000 [(370,p 0x1f3dac1ed58f6a8cae5a0e54931478c41862083102),(124,p 0x1f3dac1ed58f6a8cae5a0e4c831478c41852082902),(247,p 0x1f3dac1ed58d6a8cae520e4c831478c41852082902),(123,p 0x1f3dac1ed58d6a8cae520e4c831468a41852082902),(124,p 0x7b5a4c8420318c)] ?_
  decide +kernel

theorem step11887 : Forces 16 158 13 [1,3,10,0,6,0,9,0,0,8,0,11,12,5,2] [] Required := by
  refine priced 9999 [(417,p 0x7cd5a8baa520e44831468a41852082902),(416,p 0x6cc5a8baa520e44731458a41842082102),(1250,p 0x192d6a2a990838f1cc5162106)] ?_
  decide +kernel

theorem step6424 : Forces 16 158 12 [1,3,10,0,6,0,9,0,0,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step11881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step11882⟩, True.intro⟩, step11883⟩, True.intro⟩, step11884⟩, step11885⟩, True.intro⟩, step11886⟩, True.intro⟩, step11887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6425 : Forces 16 158 12 [1,3,10,0,6,0,9,0,0,8,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x64b5ac99084063182108)] ?_
  decide +kernel

theorem step2842 : Forces 16 158 11 [1,3,10,0,6,0,9,0,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step6418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step6419⟩, True.intro⟩, step6420⟩, True.intro⟩, step6421⟩, step6422⟩, True.intro⟩, step6423⟩, step6424⟩, step6425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2843 : Forces 16 158 11 [1,3,0,10,6,0,9,0,0,8,0,0,0,5,2] [] Required := by
  refine priced 9999 [(131,p 0x7df7cf5a8db25a0e54a31449883c718838c2),(599,p 0x7df7cd5a8cae520e4c8314398834518828c2),(19,p 0x7df64c5a8bae520e447314398834518828c2),(187,p 0x7df64c5a8bae520e44731431882c518828c2),(19,p 0x7df64b5a8baa520e44731431882c518828c2)] ?_
  decide +kernel

theorem step2844 : Forces 16 158 11 [1,3,0,0,6,10,9,0,0,8,0,0,0,5,2] [] Required := by
  refine priced 10008 [(100,p 0x7df7cf5a8cae5a0e29061482913c718838c2),(497,p 0x7df7cf5a8cae5a0e290612828f34618830c2),(100,p 0x7df7cf5a8cae520e290612828f34618830c2),(199,p 0x7df2d6b2a990838b1c318818c2),(149,p 0x1f64b5ac99084091c318818c2)] ?_
  decide +kernel

end Pure16L158
