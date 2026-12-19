import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step88498 : Forces 17 181 15 [1,3,0,0,12,0,8,0,0,10,9,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41ca92628f34618830c2),(4,p 0x861418b1ac5195cb41ca90628f34618830c2),(12,p 0x861398b1ac5195ca41c990628f34518828c2),(8,p 0x85b318b18c51754941c88e628b24418820c2),(4,p 0x36c98c59544841c78c62891c318818c2),(2,p 0xd98c61321080c63091c318818c2)] ?_
  decide +kernel

theorem step88499 : Forces 17 181 15 [1,3,14,0,12,0,8,0,0,10,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc63099084063182108)] ?_
  decide +kernel

theorem step109780 : Forces 17 181 16 [1,3,0,14,12,0,8,0,0,10,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628cb25a0e549314398834618830c2),(4,p 0x430a0c58d628cae5a0e548314398834618830c2),(12,p 0x4309cc58d628cae520e4c8314398834518828c2),(8,p 0x216cc62c63145d5250722398a24418820c2),(4,p 0xdb2631655121071e318a1c318818c2),(2,p 0x3663184c8420318c1c318818c2)] ?_
  decide +kernel

theorem step109781 : Forces 17 181 16 [1,3,15,14,12,0,8,0,0,10,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step138659 : Forces 17 181 17 [1,3,0,14,12,15,8,0,0,10,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c28316358a32c96838a4184a0a34618830c2),(4,p 0x10c28316358a32b96838a418420a34618830c2),(12,p 0x10c27316358a32b948389418420a34518828c2),(8,p 0x85b318b18c51754941c420c24418820c2),(4,p 0x1b64c62caa2420e1c318818c2),(2,p 0x1b318c2642101c318818c2)] ?_
  decide +kernel

theorem step138660 : Forces 17 181 17 [1,3,16,14,12,15,8,0,0,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step162555 : Forces 17 181 18 [1,3,0,14,12,15,8,16,0,10,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step162556 : Forces 17 181 18 [1,3,17,14,12,15,8,16,0,10,9,0,0,6,5,2] [] Required := by
  refine collision 0 4 4 7 35 ?_
  decide +kernel

theorem step162557 : Forces 17 181 18 [1,3,0,14,12,15,8,16,17,10,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 27 ?_
  decide +kernel

theorem step162558 : Forces 17 181 18 [1,3,0,14,12,15,8,16,0,10,9,17,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step162559 : Forces 17 181 18 [1,3,0,14,12,15,8,16,0,10,9,0,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step138661 : Forces 17 181 17 [1,3,0,14,12,15,8,16,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step162555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162556⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162557⟩, True.intro⟩, True.intro⟩, step162558⟩, step162559⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138662 : Forces 17 181 17 [1,3,0,14,12,15,8,0,16,10,9,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 35 ?_
  decide +kernel

theorem step138663 : Forces 17 181 17 [1,3,0,14,12,15,8,0,0,10,9,16,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step138664 : Forces 17 181 17 [1,3,0,14,12,15,8,0,0,10,9,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step109782 : Forces 17 181 16 [1,3,0,14,12,15,8,0,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138661⟩, step138662⟩, True.intro⟩, True.intro⟩, step138663⟩, step138664⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138665 : Forces 17 181 17 [1,3,0,14,12,0,8,15,0,10,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step138666 : Forces 17 181 17 [1,3,16,14,12,0,8,15,0,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step162560 : Forces 17 181 18 [1,3,0,14,12,16,8,15,0,10,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step162561 : Forces 17 181 18 [1,3,17,14,12,16,8,15,0,10,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step162562 : Forces 17 181 18 [1,3,0,14,12,16,8,15,17,10,9,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 36 ?_
  decide +kernel

theorem step162563 : Forces 17 181 18 [1,3,0,14,12,16,8,15,0,10,9,17,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step162564 : Forces 17 181 18 [1,3,0,14,12,16,8,15,0,10,9,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step138667 : Forces 17 181 17 [1,3,0,14,12,16,8,15,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step162560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162561⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162562⟩, True.intro⟩, True.intro⟩, step162563⟩, step162564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138668 : Forces 17 181 17 [1,3,0,14,12,0,8,15,16,10,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 26 ?_
  decide +kernel

theorem step162565 : Forces 17 181 18 [1,3,0,14,12,0,8,15,0,10,9,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e549314398834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e548314398834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e4c8314398834518828c2),(8,p 0x2135ac2e5250252722398a24418820c2),(4,p 0x6b5a29291e318a1c318818c2),(2,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step162566 : Forces 17 181 18 [1,3,17,14,12,0,8,15,0,10,9,16,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 35 ?_
  decide +kernel

theorem step162567 : Forces 17 181 18 [1,3,0,14,12,17,8,15,0,10,9,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step162568 : Forces 17 181 18 [1,3,0,14,12,0,8,15,17,10,9,16,0,6,5,2] [] Required := by
  refine priced 9997 [(833,p 0x10a0d60f6ac6b544c831439882c518828c2),(2500,p 0x631818c6)] ?_
  decide +kernel

theorem step162569 : Forces 17 181 18 [1,3,0,14,12,0,8,15,0,10,9,16,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step138669 : Forces 17 181 17 [1,3,0,14,12,0,8,15,0,10,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step162565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162566⟩, True.intro⟩, True.intro⟩, step162567⟩, True.intro⟩, True.intro⟩, step162568⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138670 : Forces 17 181 17 [1,3,0,14,12,0,8,15,0,10,9,0,16,6,5,2] [] Required := by
  refine priced 10005 [(556,p 0x85062c731464b4a05a4e4c831439882c518828c2),(555,p 0xc98c59525281e318a1c318818c2),(1111,p 0x18c60a4a4398c1c318818c2)] ?_
  decide +kernel

theorem step109783 : Forces 17 181 16 [1,3,0,14,12,0,8,15,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138666⟩, True.intro⟩, True.intro⟩, step138667⟩, True.intro⟩, True.intro⟩, step138668⟩, True.intro⟩, True.intro⟩, step138669⟩, step138670⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138671 : Forces 17 181 17 [1,3,0,14,12,0,8,0,15,10,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step138672 : Forces 17 181 17 [1,3,16,14,12,0,8,0,15,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step162570 : Forces 17 181 18 [1,3,0,14,12,16,8,0,15,10,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step162571 : Forces 17 181 18 [1,3,17,14,12,16,8,0,15,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 34 ?_
  decide +kernel

theorem step162572 : Forces 17 181 18 [1,3,0,14,12,16,8,17,15,10,9,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step162573 : Forces 17 181 18 [1,3,0,14,12,16,8,0,15,10,9,17,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step162574 : Forces 17 181 18 [1,3,0,14,12,16,8,0,15,10,9,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step138673 : Forces 17 181 17 [1,3,0,14,12,16,8,0,15,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step162570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162571⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162572⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162573⟩, step162574⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162575 : Forces 17 181 18 [1,3,0,14,12,0,8,16,15,10,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step162576 : Forces 17 181 18 [1,3,17,14,12,0,8,16,15,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 34 ?_
  decide +kernel

theorem step162577 : Forces 17 181 18 [1,3,0,14,12,17,8,16,15,10,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step162578 : Forces 17 181 18 [1,3,0,14,12,0,8,16,15,10,9,17,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step162579 : Forces 17 181 18 [1,3,0,14,12,0,8,16,15,10,9,0,17,6,5,2] [] Required := by
  refine priced 10000 [(588,p 0x10a0c58d62863124c831439882c518828c2),(1177,p 0x19318b1e318a24318818c2)] ?_
  decide +kernel

theorem step138674 : Forces 17 181 17 [1,3,0,14,12,0,8,16,15,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step162575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162576⟩, True.intro⟩, True.intro⟩, step162577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162578⟩, step162579⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138675 : Forces 17 181 17 [1,3,0,14,12,0,8,0,15,10,9,16,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step138676 : Forces 17 181 17 [1,3,0,14,12,0,8,0,15,10,9,0,16,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x84f62c631431892e520e4c831439882c518828c2),(1,p 0xc98c59321071e318a24318818c2)] ?_
  decide +kernel

theorem step109784 : Forces 17 181 16 [1,3,0,14,12,0,8,0,15,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138672⟩, True.intro⟩, True.intro⟩, step138673⟩, True.intro⟩, step138674⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138675⟩, step138676⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138677 : Forces 17 181 17 [1,3,0,14,12,0,8,0,0,10,9,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8cb25a0e549314398834618830c2),(4,p 0x2141ac20d58d6a8cae5a0e548314398834618830c2),(12,p 0x2141ac1cd58d6a8cae520e4c8314398834518828c2),(8,p 0x426b585d5250722398a24418820c2),(4,p 0x6b5a55121071e318a1c318818c2),(2,p 0x6b5a4c8420318c1c318818c2)] ?_
  decide +kernel

theorem step138678 : Forces 17 181 17 [1,3,16,14,12,0,8,0,0,10,9,15,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 34 ?_
  decide +kernel

theorem step138679 : Forces 17 181 17 [1,3,0,14,12,16,8,0,0,10,9,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step138680 : Forces 17 181 17 [1,3,0,14,12,0,8,16,0,10,9,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step138681 : Forces 17 181 17 [1,3,0,14,12,0,8,0,16,10,9,15,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 26 ?_
  decide +kernel

theorem step138682 : Forces 17 181 17 [1,3,0,14,12,0,8,0,0,10,9,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0xcb25a0e549314398834618830c2),(4,p 0xcae5a0e548314398834618830c2),(12,p 0xcae520e4c8314398834518828c2),(8,p 0x5d5250722398a24418820c2),(4,p 0x55121071e318a1c318818c2),(2,p 0x4c8420318c1c318818c2)] ?_
  decide +kernel

theorem step109785 : Forces 17 181 16 [1,3,0,14,12,0,8,0,0,10,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step138677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138678⟩, True.intro⟩, True.intro⟩, step138679⟩, True.intro⟩, step138680⟩, step138681⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138682⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109786 : Forces 17 181 16 [1,3,0,14,12,0,8,0,0,10,9,0,15,6,5,2] [] Required := by
  refine collision 3 5 12 15 26 ?_
  decide +kernel

theorem step88500 : Forces 17 181 15 [1,3,0,14,12,0,8,0,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109781⟩, True.intro⟩, True.intro⟩, step109782⟩, True.intro⟩, step109783⟩, step109784⟩, True.intro⟩, True.intro⟩, step109785⟩, step109786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88501 : Forces 17 181 15 [1,3,0,0,12,14,8,0,0,10,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x430a0c590628db25a0e2d061482913c718838c2),(476,p 0x759318b2a890838b1c318818c2),(477,p 0x1d318c2a890838b1c318818c2)] ?_
  decide +kernel

theorem step109787 : Forces 17 181 16 [1,3,0,0,12,0,8,14,0,10,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step109788 : Forces 17 181 16 [1,3,15,0,12,0,8,14,0,10,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step138683 : Forces 17 181 17 [1,3,0,15,12,0,8,14,0,10,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step138684 : Forces 17 181 17 [1,3,16,15,12,0,8,14,0,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step162580 : Forces 17 181 18 [1,3,0,15,12,16,8,14,0,10,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step162581 : Forces 17 181 18 [1,3,17,15,12,16,8,14,0,10,9,0,0,6,5,2] [] Required := by
  refine collision 0 4 4 7 36 ?_
  decide +kernel

theorem step162582 : Forces 17 181 18 [1,3,0,15,12,16,8,14,17,10,9,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 36 ?_
  decide +kernel

theorem step162583 : Forces 17 181 18 [1,3,0,15,12,16,8,14,0,10,9,17,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 36 ?_
  decide +kernel

theorem step162584 : Forces 17 181 18 [1,3,0,15,12,16,8,14,0,10,9,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step138685 : Forces 17 181 17 [1,3,0,15,12,16,8,14,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step162580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162582⟩, True.intro⟩, True.intro⟩, step162583⟩, step162584⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162585 : Forces 17 181 18 [1,3,0,15,12,0,8,14,16,10,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step162586 : Forces 17 181 18 [1,3,17,15,12,0,8,14,16,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 35 ?_
  decide +kernel

theorem step174048 : Forces 17 181 19 [1,3,0,15,12,17,8,14,16,10,9,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624631034618830c2),(4,p 0x430a0c58d628631234618830c2),(12,p 0x4309cc58d628631234518828c2),(8,p 0x216cc62c631424418820c2),(4,p 0xdb263161c318818c2),(2,p 0x3663181c318818c2)] ?_
  decide +kernel

theorem step174049 : Forces 17 181 19 [1,3,18,15,12,17,8,14,16,10,9,0,0,6,5,2] [] Required := by
  refine collision 0 5 7 11 49 ?_
  decide +kernel

theorem step174050 : Forces 17 181 19 [1,3,0,15,12,17,8,14,16,10,9,18,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 27 ?_
  decide +kernel

theorem step174051 : Forces 17 181 19 [1,3,0,15,12,17,8,14,16,10,9,0,18,6,5,2] [] Required := by
  refine collision 4 6 12 15 29 ?_
  decide +kernel

theorem step162587 : Forces 17 181 18 [1,3,0,15,12,17,8,14,16,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step174048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174050⟩, step174051⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162588 : Forces 17 181 18 [1,3,0,15,12,0,8,14,16,10,9,17,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step162589 : Forces 17 181 18 [1,3,0,15,12,0,8,14,16,10,9,0,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step138686 : Forces 17 181 17 [1,3,0,15,12,0,8,14,16,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step162585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162586⟩, True.intro⟩, True.intro⟩, step162587⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162588⟩, step162589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162590 : Forces 17 181 18 [1,3,0,15,12,0,8,14,0,10,9,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e549314398834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e548314398834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e4c8314398834518828c2),(8,p 0x2135ac2e5250252722398a24418820c2),(4,p 0x6b5a29291e318a1c318818c2),(2,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step162591 : Forces 17 181 18 [1,3,17,15,12,0,8,14,0,10,9,16,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 35 ?_
  decide +kernel

theorem step162592 : Forces 17 181 18 [1,3,0,15,12,17,8,14,0,10,9,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step162593 : Forces 17 181 18 [1,3,0,15,12,0,8,14,17,10,9,16,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 27 ?_
  decide +kernel

theorem step162594 : Forces 17 181 18 [1,3,0,15,12,0,8,14,0,10,9,16,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64c4a05a4e549314398834618830c2),(4,p 0x64b4a05a4e548314398834618830c2),(12,p 0x64b4a0524e4c8314398834518828c2),(8,p 0x2e5250252722398a24418820c2),(4,p 0x29291e318a1c318818c2),(2,p 0x94a4318c1c318818c2)] ?_
  decide +kernel

theorem step138687 : Forces 17 181 17 [1,3,0,15,12,0,8,14,0,10,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step162590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162591⟩, True.intro⟩, True.intro⟩, step162592⟩, True.intro⟩, True.intro⟩, step162593⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138688 : Forces 17 181 17 [1,3,0,15,12,0,8,14,0,10,9,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step109789 : Forces 17 181 16 [1,3,0,15,12,0,8,14,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138684⟩, True.intro⟩, True.intro⟩, step138685⟩, True.intro⟩, True.intro⟩, step138686⟩, True.intro⟩, True.intro⟩, step138687⟩, step138688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138689 : Forces 17 181 17 [1,3,0,0,12,15,8,14,0,10,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292612928f34618830c2),(4,p 0x10c28316358a325a502d2714930f34618830c2),(12,p 0x10c27316358a325a50292712930f34518828c2),(8,p 0x85b318b18c517292812938b24418820c2),(4,p 0x6d9318b1494891c318818c2),(2,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step138690 : Forces 17 181 17 [1,3,16,0,12,15,8,14,0,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step162595 : Forces 17 181 18 [1,3,0,16,12,15,8,14,0,10,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step162596 : Forces 17 181 18 [1,3,17,16,12,15,8,14,0,10,9,0,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 37 ?_
  decide +kernel

theorem step162597 : Forces 17 181 18 [1,3,0,16,12,15,8,14,17,10,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 27 ?_
  decide +kernel

theorem step162598 : Forces 17 181 18 [1,3,0,16,12,15,8,14,0,10,9,17,0,6,5,2] [] Required := by
  refine priced 10007 [(556,p 0x42835841ab20d51b312818938b4984a4a3c718838c2),(555,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step162599 : Forces 17 181 18 [1,3,0,16,12,15,8,14,0,10,9,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 15 28 ?_
  decide +kernel

theorem step138691 : Forces 17 181 17 [1,3,0,16,12,15,8,14,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step162595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162597⟩, True.intro⟩, True.intro⟩, step162598⟩, step162599⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138692 : Forces 17 181 17 [1,3,0,0,12,15,8,14,16,10,9,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 35 ?_
  decide +kernel

theorem step138693 : Forces 17 181 17 [1,3,0,0,12,15,8,14,0,10,9,16,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step138694 : Forces 17 181 17 [1,3,0,0,12,15,8,14,0,10,9,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step109790 : Forces 17 181 16 [1,3,0,0,12,15,8,14,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138690⟩, step138691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138692⟩, True.intro⟩, True.intro⟩, step138693⟩, step138694⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109791 : Forces 17 181 16 [1,3,0,0,12,0,8,14,15,10,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x861398b18c50c624990628f2c518828c2),(834,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step109792 : Forces 17 181 16 [1,3,0,0,12,0,8,14,0,10,9,15,0,6,5,2] [] Required := by
  refine priced 9998 [(769,p 0x2141ac1ed58d6a8c96940b49c990628f2c518828c2),(769,p 0x6b5a25290e63091c318818c2),(770,p 0x4a5218c61218c6),(769,p 0x63182108)] ?_
  decide +kernel

theorem step109793 : Forces 17 181 16 [1,3,0,0,12,0,8,14,0,10,9,0,15,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x10a0c58e628c96940b49c990628f2c518828c2),(1250,p 0x3263165494a078c628b1c318818c2),(833,p 0xc98c58a4a478c62891c318818c2)] ?_
  decide +kernel

theorem step88502 : Forces 17 181 15 [1,3,0,0,12,0,8,14,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109788⟩, step109789⟩, True.intro⟩, step109790⟩, True.intro⟩, True.intro⟩, step109791⟩, True.intro⟩, True.intro⟩, step109792⟩, step109793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109794 : Forces 17 181 16 [1,3,0,0,12,0,8,0,14,10,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step109795 : Forces 17 181 16 [1,3,15,0,12,0,8,0,14,10,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step138695 : Forces 17 181 17 [1,3,0,15,12,0,8,0,14,10,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step138696 : Forces 17 181 17 [1,3,16,15,12,0,8,0,14,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step138697 : Forces 17 181 17 [1,3,0,15,12,16,8,0,14,10,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step138698 : Forces 17 181 17 [1,3,0,15,12,0,8,16,14,10,9,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step162600 : Forces 17 181 18 [1,3,0,15,12,0,8,0,14,10,9,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e549314398834618830c2),(4,p 0x8506b0835635aa2e5a0e548314398834618830c2),(12,p 0x8506b0735635aa2e520e4c8314398834518828c2),(8,p 0x109ad615250722398a24418820c2),(4,p 0x1ad69121071e318a1c318818c2),(2,p 0x1ad688420318c1c318818c2)] ?_
  decide +kernel

theorem step162601 : Forces 17 181 18 [1,3,17,15,12,0,8,0,14,10,9,16,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 35 ?_
  decide +kernel

theorem step162602 : Forces 17 181 18 [1,3,0,15,12,17,8,0,14,10,9,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step162603 : Forces 17 181 18 [1,3,0,15,12,0,8,17,14,10,9,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step162604 : Forces 17 181 18 [1,3,0,15,12,0,8,0,14,10,9,16,17,6,5,2] [] Required := by
  refine collision 8 11 11 13 33 ?_
  decide +kernel

theorem step138699 : Forces 17 181 17 [1,3,0,15,12,0,8,0,14,10,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step162600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162601⟩, True.intro⟩, True.intro⟩, step162602⟩, True.intro⟩, step162603⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162604⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138700 : Forces 17 181 17 [1,3,0,15,12,0,8,0,14,10,9,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step109796 : Forces 17 181 16 [1,3,0,15,12,0,8,0,14,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138696⟩, True.intro⟩, True.intro⟩, step138697⟩, True.intro⟩, step138698⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138699⟩, step138700⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138701 : Forces 17 181 17 [1,3,0,0,12,15,8,0,14,10,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290612828f34618830c2),(4,p 0x2185062c6b1431892e5a0e290610828f34618830c2),(12,p 0x2184e62c6b1431892e520e250610828f34518828c2),(8,p 0x85b318b18c515250710830b24418820c2),(4,p 0x1b64c62c89083891c318818c2),(2,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step138702 : Forces 17 181 17 [1,3,16,0,12,15,8,0,14,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step162605 : Forces 17 181 18 [1,3,0,16,12,15,8,0,14,10,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step162606 : Forces 17 181 18 [1,3,17,16,12,15,8,0,14,10,9,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 33 ?_
  decide +kernel

theorem step174052 : Forces 17 181 19 [1,3,0,16,12,15,8,17,14,10,9,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624631034618830c2),(4,p 0x430a0c58d628631234618830c2),(12,p 0x4309cc58d628631234518828c2),(8,p 0x216cc62c631424418820c2),(4,p 0xdb263161c318818c2),(2,p 0x3663181c318818c2)] ?_
  decide +kernel

theorem step174053 : Forces 17 181 19 [1,3,18,16,12,15,8,17,14,10,9,0,0,6,5,2] [] Required := by
  refine collision 0 5 7 11 50 ?_
  decide +kernel

theorem step174054 : Forces 17 181 19 [1,3,0,16,12,15,8,17,14,10,9,18,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step174055 : Forces 17 181 19 [1,3,0,16,12,15,8,17,14,10,9,0,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step162607 : Forces 17 181 18 [1,3,0,16,12,15,8,17,14,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step174052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174053⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174054⟩, step174055⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162608 : Forces 17 181 18 [1,3,0,16,12,15,8,0,14,10,9,17,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x8506b0835641aa1cd499310716830a41442083c718838c2),(769,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step162609 : Forces 17 181 18 [1,3,0,16,12,15,8,0,14,10,9,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 15 28 ?_
  decide +kernel

theorem step138703 : Forces 17 181 17 [1,3,0,16,12,15,8,0,14,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step162605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162607⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162608⟩, step162609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138704 : Forces 17 181 17 [1,3,0,0,12,15,8,16,14,10,9,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step138705 : Forces 17 181 17 [1,3,0,0,12,15,8,0,14,10,9,16,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step138706 : Forces 17 181 17 [1,3,0,0,12,15,8,0,14,10,9,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step109797 : Forces 17 181 16 [1,3,0,0,12,15,8,0,14,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138702⟩, step138703⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138704⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138705⟩, step138706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109798 : Forces 17 181 16 [1,3,0,0,12,0,8,15,14,10,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x861398b18c50c624990628f2c518828c2),(834,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step109799 : Forces 17 181 16 [1,3,0,0,12,0,8,0,14,10,9,15,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step109800 : Forces 17 181 16 [1,3,0,0,12,0,8,0,14,10,9,0,15,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x3663164c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step88503 : Forces 17 181 15 [1,3,0,0,12,0,8,0,14,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109795⟩, step109796⟩, True.intro⟩, step109797⟩, True.intro⟩, step109798⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109799⟩, step109800⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88504 : Forces 17 181 15 [1,3,0,0,12,0,8,0,0,10,9,14,0,6,5,2] [] Required := by
  refine priced 9997 [(217,p 0x42835841ab20d51b64c41ca9262913c718838c2),(435,p 0x42835841ab1cd5195cb41c990628f34518828c2),(218,p 0x6b5a55121070e63091c318818c2),(217,p 0x1321080c63091c318818c2),(1087,p 0x26421018c61218c6)] ?_
  decide +kernel

theorem step88505 : Forces 17 181 15 [1,3,0,0,12,0,8,0,0,10,9,0,14,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x21418b1cc5195cb41c990628f2c518828c2),(1250,p 0xc98c5954c841c78c628b1c318818c2),(833,p 0xc98c59544841c78c62891c318818c2)] ?_
  decide +kernel

theorem step71441 : Forces 17 181 14 [1,3,0,0,12,0,8,0,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step88498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88499⟩, step88500⟩, True.intro⟩, step88501⟩, True.intro⟩, step88502⟩, step88503⟩, True.intro⟩, True.intro⟩, step88504⟩, step88505⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52787 : Forces 17 181 13 [1,3,0,0,12,0,8,0,0,10,9,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71441
  decide +kernel

theorem step52788 : Forces 17 181 13 [1,3,0,0,0,12,8,0,0,10,9,0,0,6,5,2] [] Required := by
  refine priced 9996 [(444,p 0x861418b20c51b64b41c5a0c4d13c718838c2),(445,p 0x85b318b18c51754941c420c3cb24418820c2),(222,p 0x1b318c2642102c91c318818c2)] ?_
  decide +kernel

theorem step88506 : Forces 17 181 15 [1,3,0,0,0,0,8,12,0,10,9,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931281693954cf34618830c2),(4,p 0x861418b1ac5192d2816939544f34618830c2),(12,p 0x861398b1ac5192d2814939344f34518828c2),(8,p 0x85b318b18c51729281293913cb24418820c2),(4,p 0x6d9318b14948f3491c318818c2),(2,p 0x1b318c12948d2c91c318818c2)] ?_
  decide +kernel

theorem step88507 : Forces 17 181 15 [1,3,14,0,0,0,8,12,0,10,9,0,0,6,5,2] [] Required := by
  refine priced 10000 [(10000,p 0x18c6094a46962108)] ?_
  decide +kernel

theorem step109801 : Forces 17 181 16 [1,3,0,14,0,0,8,12,0,10,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49caa6394834618830c2),(4,p 0x430a0c58d628c96940b49caa2394834618830c2),(12,p 0x4309cc58d628c96940a49c9a2394834518828c2),(8,p 0x42d98c58c628b94940949c89e294824418820c2),(4,p 0xdb2631629291e314a1c318818c2),(2,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step109802 : Forces 17 181 16 [1,3,15,14,0,0,8,12,0,10,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step138707 : Forces 17 181 17 [1,3,0,14,15,0,8,12,0,10,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step138708 : Forces 17 181 17 [1,3,16,14,15,0,8,12,0,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step162610 : Forces 17 181 18 [1,3,0,14,15,16,8,12,0,10,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step162611 : Forces 17 181 18 [1,3,17,14,15,16,8,12,0,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step162612 : Forces 17 181 18 [1,3,0,14,15,16,8,12,17,10,9,0,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 36 ?_
  decide +kernel

theorem step162613 : Forces 17 181 18 [1,3,0,14,15,16,8,12,0,10,9,17,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 36 ?_
  decide +kernel

theorem step162614 : Forces 17 181 18 [1,3,0,14,15,16,8,12,0,10,9,0,17,6,5,2] [] Required := by
  refine priced 10003 [(278,p 0x10a0c590628c96940b49c524c34618830c2),(1111,p 0x74c62c63145ca4a04a4e24418820c2)] ?_
  decide +kernel

theorem step138709 : Forces 17 181 17 [1,3,0,14,15,16,8,12,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step162610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162611⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162612⟩, True.intro⟩, True.intro⟩, step162613⟩, step162614⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138710 : Forces 17 181 17 [1,3,0,14,15,0,8,12,16,10,9,0,0,6,5,2] [] Required := by
  refine priced 10002 [(476,p 0x4309cc58d62863124c831439882c518828c2),(953,p 0x10b66316318a22398a24418820c2),(952,p 0xc630318c)] ?_
  decide +kernel

theorem step138711 : Forces 17 181 17 [1,3,0,14,15,0,8,12,0,10,9,16,0,6,5,2] [] Required := by
  refine priced 9998 [(769,p 0x10a0d60f6ac6b5464b4a05a4e4c831439882c518828c2),(769,p 0x1ad6894a4318c1c318818c2),(770,p 0x12948631818c6)] ?_
  decide +kernel

theorem step138712 : Forces 17 181 17 [1,3,0,14,15,0,8,12,0,10,9,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step109803 : Forces 17 181 16 [1,3,0,14,15,0,8,12,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138708⟩, True.intro⟩, True.intro⟩, step138709⟩, True.intro⟩, True.intro⟩, step138710⟩, True.intro⟩, True.intro⟩, step138711⟩, step138712⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138713 : Forces 17 181 17 [1,3,0,14,0,15,8,12,0,10,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step138714 : Forces 17 181 17 [1,3,16,14,0,15,8,12,0,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step162615 : Forces 17 181 18 [1,3,0,14,16,15,8,12,0,10,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step162616 : Forces 17 181 18 [1,3,17,14,16,15,8,12,0,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step162617 : Forces 17 181 18 [1,3,0,14,16,15,8,12,17,10,9,0,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 39 ?_
  decide +kernel

theorem step162618 : Forces 17 181 18 [1,3,0,14,16,15,8,12,0,10,9,17,0,6,5,2] [] Required := by
  refine priced 9997 [(571,p 0x42835841ab20d519312818938b4984a4a3c618830c2),(858,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step162619 : Forces 17 181 18 [1,3,0,14,16,15,8,12,0,10,9,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step138715 : Forces 17 181 17 [1,3,0,14,16,15,8,12,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step162615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162617⟩, True.intro⟩, True.intro⟩, step162618⟩, step162619⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138716 : Forces 17 181 17 [1,3,0,14,0,15,8,12,16,10,9,0,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 35 ?_
  decide +kernel

theorem step138717 : Forces 17 181 17 [1,3,0,14,0,15,8,12,0,10,9,16,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step138718 : Forces 17 181 17 [1,3,0,14,0,15,8,12,0,10,9,0,16,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c12948529418c6)] ?_
  decide +kernel

theorem step109804 : Forces 17 181 16 [1,3,0,14,0,15,8,12,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138714⟩, True.intro⟩, step138715⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138716⟩, True.intro⟩, True.intro⟩, step138717⟩, step138718⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109805 : Forces 17 181 16 [1,3,0,14,0,0,8,12,15,10,9,0,0,6,5,2] [] Required := by
  refine priced 10002 [(476,p 0x861398b1ac50c6249a239482c518828c2),(953,p 0x42d98c58c62889e294824418820c2),(952,p 0x318c1a294a)] ?_
  decide +kernel

theorem step109806 : Forces 17 181 16 [1,3,0,14,0,0,8,12,0,10,9,15,0,6,5,2] [] Required := by
  refine priced 9999 [(714,p 0x2141ac20d58d6a8c96940b49c9a239482c518828c2),(715,p 0x6b5a25291e294a1c318818c2),(1428,p 0x4a5234529418c6),(714,p 0x1a294a)] ?_
  decide +kernel

theorem step109807 : Forces 17 181 16 [1,3,0,14,0,0,8,12,0,10,9,0,15,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x10a0c58e628c96940b49c9a239482c518828c2),(625,p 0xd98c58c628b94940949c89e294824418820c2),(833,p 0xc98c58a4a479629481c318818c2),(1458,p 0x1a294a)] ?_
  decide +kernel

theorem step88508 : Forces 17 181 15 [1,3,0,14,0,0,8,12,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109802⟩, True.intro⟩, step109803⟩, step109804⟩, True.intro⟩, True.intro⟩, step109805⟩, True.intro⟩, True.intro⟩, step109806⟩, step109807⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109808 : Forces 17 181 16 [1,3,0,0,14,0,8,12,0,10,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step109809 : Forces 17 181 16 [1,3,15,0,14,0,8,12,0,10,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step138719 : Forces 17 181 17 [1,3,0,15,14,0,8,12,0,10,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step138720 : Forces 17 181 17 [1,3,16,15,14,0,8,12,0,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step162620 : Forces 17 181 18 [1,3,0,15,14,16,8,12,0,10,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step162621 : Forces 17 181 18 [1,3,17,15,14,16,8,12,0,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step162622 : Forces 17 181 18 [1,3,0,15,14,16,8,12,17,10,9,0,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 36 ?_
  decide +kernel

theorem step162623 : Forces 17 181 18 [1,3,0,15,14,16,8,12,0,10,9,17,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 36 ?_
  decide +kernel

theorem step162624 : Forces 17 181 18 [1,3,0,15,14,16,8,12,0,10,9,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step138721 : Forces 17 181 17 [1,3,0,15,14,16,8,12,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step162620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162622⟩, True.intro⟩, True.intro⟩, step162623⟩, step162624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138722 : Forces 17 181 17 [1,3,0,15,14,0,8,12,16,10,9,0,0,6,5,2] [] Required := by
  refine priced 10002 [(476,p 0x4309cc58d62863124c831439882c518828c2),(953,p 0x10b66316318a22398a24418820c2),(952,p 0xc630318c)] ?_
  decide +kernel

theorem step138723 : Forces 17 181 17 [1,3,0,15,14,0,8,12,0,10,9,16,0,6,5,2] [] Required := by
  refine priced 9998 [(769,p 0x10a0d60f6ac6b5464b4a05a4e4c831439882c518828c2),(769,p 0x1ad6894a4318c1c318818c2),(770,p 0x12948631818c6)] ?_
  decide +kernel

theorem step138724 : Forces 17 181 17 [1,3,0,15,14,0,8,12,0,10,9,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step109810 : Forces 17 181 16 [1,3,0,15,14,0,8,12,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138720⟩, True.intro⟩, True.intro⟩, step138721⟩, True.intro⟩, True.intro⟩, step138722⟩, True.intro⟩, True.intro⟩, step138723⟩, step138724⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138725 : Forces 17 181 17 [1,3,0,0,14,15,8,12,0,10,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292612928f34618830c2),(4,p 0x10c28316358a325a502d2714930f34618830c2),(12,p 0x10c27316358a325a50292712930f34518828c2),(8,p 0x85b318b18c517292812938b24418820c2),(4,p 0x6d9318b1494891c318818c2),(2,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step138726 : Forces 17 181 17 [1,3,16,0,14,15,8,12,0,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step162625 : Forces 17 181 18 [1,3,0,16,14,15,8,12,0,10,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step162626 : Forces 17 181 18 [1,3,17,16,14,15,8,12,0,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step162627 : Forces 17 181 18 [1,3,0,16,14,15,8,12,17,10,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 29 ?_
  decide +kernel

theorem step162628 : Forces 17 181 18 [1,3,0,16,14,15,8,12,0,10,9,17,0,6,5,2] [] Required := by
  refine priced 9997 [(571,p 0x42835841ab20d519312818938b4984a4a3c618830c2),(858,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step162629 : Forces 17 181 18 [1,3,0,16,14,15,8,12,0,10,9,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step138727 : Forces 17 181 17 [1,3,0,16,14,15,8,12,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step162625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162626⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162627⟩, True.intro⟩, True.intro⟩, step162628⟩, step162629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138728 : Forces 17 181 17 [1,3,0,0,14,15,8,12,16,10,9,0,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 35 ?_
  decide +kernel

theorem step138729 : Forces 17 181 17 [1,3,0,0,14,15,8,12,0,10,9,16,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step138730 : Forces 17 181 17 [1,3,0,0,14,15,8,12,0,10,9,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step109811 : Forces 17 181 16 [1,3,0,0,14,15,8,12,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138726⟩, step138727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138728⟩, True.intro⟩, True.intro⟩, step138729⟩, step138730⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109812 : Forces 17 181 16 [1,3,0,0,14,0,8,12,15,10,9,0,0,6,5,2] [] Required := by
  refine priced 10000 [(111,p 0x2185062c8314358918c40c61cb9462913c718838c2),(667,p 0x861398b18c50c624990628f2c518828c2),(222,p 0x42d98c58c62888e628b24418820c2),(333,p 0x1b318c0e63091c318818c2)] ?_
  decide +kernel

theorem step109813 : Forces 17 181 16 [1,3,0,0,14,0,8,12,0,10,9,15,0,6,5,2] [] Required := by
  refine priced 9998 [(769,p 0x2141ac1ed58d6a8c96940b49c990628f2c518828c2),(769,p 0x6b5a25290e63091c318818c2),(770,p 0x4a5218c61218c6),(769,p 0x63182108)] ?_
  decide +kernel

theorem step109814 : Forces 17 181 16 [1,3,0,0,14,0,8,12,0,10,9,0,15,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x10a0c58e628c96940b49c990628f2c518828c2),(1250,p 0x3263165494a078c628b1c318818c2),(833,p 0xc98c58a4a478c62891c318818c2)] ?_
  decide +kernel

theorem step88509 : Forces 17 181 15 [1,3,0,0,14,0,8,12,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109809⟩, step109810⟩, True.intro⟩, step109811⟩, True.intro⟩, True.intro⟩, step109812⟩, True.intro⟩, True.intro⟩, step109813⟩, step109814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88510 : Forces 17 181 15 [1,3,0,0,0,14,8,12,0,10,9,0,0,6,5,2] [] Required := by
  refine priced 10006 [(455,p 0x430a0c590628c98940b49c5a4c4d13c618830c2),(454,p 0x216cc62c63145ca4a04a4e3cd24418820c2),(455,p 0x6cc6304a522c91c318818c2)] ?_
  decide +kernel

theorem step88511 : Forces 17 181 15 [1,3,0,0,0,0,8,12,14,10,9,0,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x2185062c6b14318918c41544f2c518828c2),(4,p 0x85b318b18c5113cb24418820c2),(3,p 0xc6306962108)] ?_
  decide +kernel

theorem step88512 : Forces 17 181 15 [1,3,0,0,0,0,8,12,0,10,9,14,0,6,5,2] [] Required := by
  refine priced 40 [(1,p 0x42835841ab1cd519312816939545134518828c2),(2,p 0x4283583dab1ad5192d2814939344f2c518828c2),(2,p 0x35ad12948f2c91c318818c2),(5,p 0x25291a59218c6),(1,p 0x1a59218c6)] ?_
  decide +kernel

theorem step88513 : Forces 17 181 15 [1,3,0,0,0,0,8,12,0,10,9,0,14,6,5,2] [] Required := by
  refine collision 6 8 12 14 20 ?_
  decide +kernel

theorem step71442 : Forces 17 181 14 [1,3,0,0,0,0,8,12,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step88506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88507⟩, step88508⟩, step88509⟩, step88510⟩, True.intro⟩, True.intro⟩, step88511⟩, True.intro⟩, True.intro⟩, step88512⟩, step88513⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52789 : Forces 17 181 13 [1,3,0,0,0,0,8,12,0,10,9,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71442
  decide +kernel

end Pure17L181
