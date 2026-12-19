import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42723 : Forces 14 118 11 [3,1,0,0,9,0,8,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step42724 : Forces 14 118 11 [3,1,10,0,9,0,8,6,0,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step81609 : Forces 14 118 12 [3,1,0,10,9,0,8,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step81610 : Forces 14 118 12 [3,1,11,10,9,0,8,6,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step81611 : Forces 14 118 12 [3,1,0,10,9,11,8,6,0,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step129784 : Forces 14 118 13 [3,1,0,10,9,0,8,6,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step129785 : Forces 14 118 13 [3,1,12,10,9,0,8,6,11,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c99062873103186),(2,p 0x1b6ca52452904473143188),(2,p 0x1b294a1e318a)] ?_
  decide +kernel

theorem step129786 : Forces 14 118 13 [3,1,0,10,9,12,8,6,11,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step129787 : Forces 14 118 13 [3,1,0,10,9,0,8,6,11,12,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step129788 : Forces 14 118 13 [3,1,0,10,9,0,8,6,11,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step81612 : Forces 14 118 12 [3,1,0,10,9,0,8,6,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step129784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129785⟩, True.intro⟩, True.intro⟩, step129786⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129787⟩, step129788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81613 : Forces 14 118 12 [3,1,0,10,9,0,8,6,0,11,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x366ad46cb4a0524e4c831441882c518828c2),(1,p 0x366ad45ca4a04a4e44831431882c518820c2)] ?_
  decide +kernel

theorem step129789 : Forces 14 118 13 [3,1,0,10,9,0,8,6,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step129790 : Forces 14 118 13 [3,1,12,10,9,0,8,6,0,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step159042 : Forces 14 118 14 [3,1,0,10,9,12,8,6,0,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step159043 : Forces 14 118 14 [3,1,13,10,9,12,8,6,0,0,11,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step159044 : Forces 14 118 14 [3,1,0,10,9,12,8,6,13,0,11,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step159045 : Forces 14 118 14 [3,1,0,10,9,12,8,6,0,13,11,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step129791 : Forces 14 118 13 [3,1,0,10,9,12,8,6,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step159042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159043⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159044⟩, step159045⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129792 : Forces 14 118 13 [3,1,0,10,9,0,8,6,12,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step159046 : Forces 14 118 14 [3,1,0,10,9,0,8,6,0,12,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step159047 : Forces 14 118 14 [3,1,13,10,9,0,8,6,0,12,11,5,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step159048 : Forces 14 118 14 [3,1,0,10,9,13,8,6,0,12,11,5,2] [] Required := by
  refine collision 4 7 9 13 30 ?_
  decide +kernel

theorem step159049 : Forces 14 118 14 [3,1,0,10,9,0,8,6,13,12,11,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step129793 : Forces 14 118 13 [3,1,0,10,9,0,8,6,0,12,11,5,2] [] Required := by
  refine splitGap ?_ step159046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159047⟩, True.intro⟩, True.intro⟩, step159048⟩, True.intro⟩, True.intro⟩, step159049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81614 : Forces 14 118 12 [3,1,0,10,9,0,8,6,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step129789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129790⟩, True.intro⟩, True.intro⟩, step129791⟩, True.intro⟩, True.intro⟩, step129792⟩, step129793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42725 : Forces 14 118 11 [3,1,0,10,9,0,8,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step81609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81610⟩, True.intro⟩, True.intro⟩, step81611⟩, True.intro⟩, True.intro⟩, step81612⟩, step81613⟩, step81614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42726 : Forces 14 118 11 [3,1,0,0,9,10,8,6,0,0,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x36daa5250252712930d24418820c2)] ?_
  decide +kernel

theorem step81615 : Forces 14 118 12 [3,1,0,0,9,0,8,6,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step81616 : Forces 14 118 12 [3,1,11,0,9,0,8,6,10,0,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x36d96a48a520528e4c831468a41852082902),(477,p 0xd94a5073182108),(476,p 0xb94a5073182108),(476,p 0xb94a5063182108),(952,p 0x2e5294)] ?_
  decide +kernel

theorem step129794 : Forces 14 118 13 [3,1,0,11,9,0,8,6,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step129795 : Forces 14 118 13 [3,1,12,11,9,0,8,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step129796 : Forces 14 118 13 [3,1,0,11,9,12,8,6,10,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step129797 : Forces 14 118 13 [3,1,0,11,9,0,8,6,10,12,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step159050 : Forces 14 118 14 [3,1,0,11,9,0,8,6,10,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step159051 : Forces 14 118 14 [3,1,13,11,9,0,8,6,10,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step159052 : Forces 14 118 14 [3,1,0,11,9,13,8,6,10,0,12,5,2] [] Required := by
  refine priced 9999 [(833,p 0xd9aa48b520528e2c518828c2),(834,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step159053 : Forces 14 118 14 [3,1,0,11,9,0,8,6,10,13,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step129798 : Forces 14 118 13 [3,1,0,11,9,0,8,6,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step159050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159051⟩, True.intro⟩, True.intro⟩, step159052⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159053⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81617 : Forces 14 118 12 [3,1,0,11,9,0,8,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step129794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129795⟩, True.intro⟩, True.intro⟩, step129796⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129797⟩, step129798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81618 : Forces 14 118 12 [3,1,0,0,9,11,8,6,10,0,0,5,2] [] Required := by
  refine priced 10006 [(278,p 0x36d9aa48d520528e294614a29134618830c2),(278,p 0x1b6cd5246290294714a31134618830c2),(1111,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step81619 : Forces 14 118 12 [3,1,0,0,9,0,8,6,10,11,0,5,2] [] Required := by
  refine priced 9997 [(690,p 0x1b356a1ab48b5a0992628f2c518828c2),(344,p 0xd9ab50d5a4990628d2c518828c2),(345,p 0x18c60e18c4)] ?_
  decide +kernel

theorem step81620 : Forces 14 118 12 [3,1,0,0,9,0,8,6,10,0,11,5,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step42727 : Forces 14 118 11 [3,1,0,0,9,0,8,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step81615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81616⟩, step81617⟩, True.intro⟩, step81618⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81619⟩, step81620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81621 : Forces 14 118 12 [3,1,0,0,9,0,8,6,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step81622 : Forces 14 118 12 [3,1,11,0,9,0,8,6,0,10,0,5,2] [] Required := by
  refine priced 10000 [(526,p 0x366ad45ca4a0524e44831468a41852082902),(1053,p 0x366ad454a4a04a4e44731458841842082102),(1053,p 0x94a4318c)] ?_
  decide +kernel

theorem step81623 : Forces 14 118 12 [3,1,0,11,9,0,8,6,0,10,0,5,2] [] Required := by
  refine priced 10000 [(256,p 0x366ad46cb4a0524e4c831441882c518828c2),(257,p 0x366ad46cb4a0524e4c831439882c518828c2),(256,p 0x366ad45ca4a0524e44831439882c518828c2),(513,p 0x366ad454a4a04a4e447314318824418820c2)] ?_
  decide +kernel

theorem step129799 : Forces 14 118 13 [3,1,0,0,9,11,8,6,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step129800 : Forces 14 118 13 [3,1,12,0,9,11,8,6,0,10,0,5,2] [] Required := by
  refine priced 13 [(1,p 0xd9ab517292814938949868a41852082102),(1,p 0x6cd5a8a94940949c58841842082102)] ?_
  decide +kernel

theorem step129801 : Forces 14 118 13 [3,1,0,12,9,11,8,6,0,10,0,5,2] [] Required := by
  refine priced 10003 [(286,p 0x6cd5a8d96940a49c524c2c518828c2),(285,p 0x6cd5a8b94940a49c4a4c2c518820c2),(858,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step129802 : Forces 14 118 13 [3,1,0,0,9,11,8,6,12,10,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step129803 : Forces 14 118 13 [3,1,0,0,9,11,8,6,0,10,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step81624 : Forces 14 118 12 [3,1,0,0,9,11,8,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step129799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129800⟩, step129801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129802⟩, True.intro⟩, step129803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81625 : Forces 14 118 12 [3,1,0,0,9,0,8,6,11,10,0,5,2] [] Required := by
  refine priced 9997 [(690,p 0x1b356a1ab48b5a0992628f2c518828c2),(344,p 0xd9ab50d5a4990628d2c518828c2),(345,p 0x18c60e18c4)] ?_
  decide +kernel

theorem step129804 : Forces 14 118 13 [3,1,0,0,9,0,8,6,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step129805 : Forces 14 118 13 [3,1,12,0,9,0,8,6,0,10,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step129806 : Forces 14 118 13 [3,1,0,12,9,0,8,6,0,10,11,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step129807 : Forces 14 118 13 [3,1,0,0,9,12,8,6,0,10,11,5,2] [] Required := by
  refine collision 5 8 9 12 26 ?_
  decide +kernel

theorem step129808 : Forces 14 118 13 [3,1,0,0,9,0,8,6,12,10,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step81626 : Forces 14 118 12 [3,1,0,0,9,0,8,6,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step129804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129805⟩, step129806⟩, True.intro⟩, step129807⟩, True.intro⟩, True.intro⟩, step129808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42728 : Forces 14 118 11 [3,1,0,0,9,0,8,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step81621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81622⟩, step81623⟩, True.intro⟩, step81624⟩, True.intro⟩, True.intro⟩, step81625⟩, True.intro⟩, step81626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81627 : Forces 14 118 12 [3,1,0,0,9,0,8,6,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step81628 : Forces 14 118 12 [3,1,11,0,9,0,8,6,0,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step129809 : Forces 14 118 13 [3,1,0,11,9,0,8,6,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step129810 : Forces 14 118 13 [3,1,12,11,9,0,8,6,0,0,10,5,2] [] Required := by
  refine priced 10000 [(517,p 0x36d96940a49c99062873103186),(62,p 0x1b5ca4a04a4e4483143988),(445,p 0x1b5ca4a04a4e4473143188),(27,p 0x1b5c94a04a4e3c73143188),(10,p 0xca64a503c63143188),(99,p 0x5d325281e318a),(275,p 0x55325281e318a),(89,p 0x55325281a318a),(10,p 0x5494a4318c),(179,p 0x94a4318c)] ?_
  decide +kernel

theorem step129811 : Forces 14 118 13 [3,1,0,11,9,12,8,6,0,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step159054 : Forces 14 118 14 [3,1,0,11,9,0,8,6,12,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step159055 : Forces 14 118 14 [3,1,13,11,9,0,8,6,12,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step159056 : Forces 14 118 14 [3,1,0,11,9,13,8,6,12,0,10,5,2] [] Required := by
  refine priced 9999 [(833,p 0xd9aa48b520528e2c518828c2),(834,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step159057 : Forces 14 118 14 [3,1,0,11,9,0,8,6,12,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step129812 : Forces 14 118 13 [3,1,0,11,9,0,8,6,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step159054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159055⟩, True.intro⟩, True.intro⟩, step159056⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159057⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159058 : Forces 14 118 14 [3,1,0,11,9,0,8,6,0,12,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step159059 : Forces 14 118 14 [3,1,13,11,9,0,8,6,0,12,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step159060 : Forces 14 118 14 [3,1,0,11,9,13,8,6,0,12,10,5,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step159061 : Forces 14 118 14 [3,1,0,11,9,0,8,6,13,12,10,5,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step129813 : Forces 14 118 13 [3,1,0,11,9,0,8,6,0,12,10,5,2] [] Required := by
  refine splitGap ?_ step159058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159059⟩, True.intro⟩, True.intro⟩, step159060⟩, True.intro⟩, True.intro⟩, step159061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81629 : Forces 14 118 12 [3,1,0,11,9,0,8,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step129809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129810⟩, True.intro⟩, True.intro⟩, step129811⟩, True.intro⟩, True.intro⟩, step129812⟩, step129813⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81630 : Forces 14 118 12 [3,1,0,0,9,11,8,6,0,0,10,5,2] [] Required := by
  refine priced 10001 [(417,p 0x1b6cc4a0524e25261292912c518828c2),(416,p 0x6d5292812938d24418820c2),(1250,p 0x2e992940b1c318818c2)] ?_
  decide +kernel

theorem step81631 : Forces 14 118 12 [3,1,0,0,9,0,8,6,11,0,10,5,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step129814 : Forces 14 118 13 [3,1,0,0,9,0,8,6,0,11,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step129815 : Forces 14 118 13 [3,1,12,0,9,0,8,6,0,11,10,5,2] [] Required := by
  refine priced 5 [(1,p 0x54a4a04a4e44731458841842082102)] ?_
  decide +kernel

theorem step129816 : Forces 14 118 13 [3,1,0,12,9,0,8,6,0,11,10,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step129817 : Forces 14 118 13 [3,1,0,0,9,12,8,6,0,11,10,5,2] [] Required := by
  refine collision 5 8 9 12 26 ?_
  decide +kernel

theorem step129818 : Forces 14 118 13 [3,1,0,0,9,0,8,6,12,11,10,5,2] [] Required := by
  refine collision 6 9 9 12 26 ?_
  decide +kernel

theorem step81632 : Forces 14 118 12 [3,1,0,0,9,0,8,6,0,11,10,5,2] [] Required := by
  refine splitGap ?_ step129814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129815⟩, step129816⟩, True.intro⟩, step129817⟩, True.intro⟩, True.intro⟩, step129818⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42729 : Forces 14 118 11 [3,1,0,0,9,0,8,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step81627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81628⟩, step81629⟩, True.intro⟩, step81630⟩, True.intro⟩, True.intro⟩, step81631⟩, step81632⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22578 : Forces 14 118 10 [3,1,0,0,9,0,8,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step42723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42724⟩, step42725⟩, True.intro⟩, step42726⟩, True.intro⟩, True.intro⟩, step42727⟩, step42728⟩, step42729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22579 : Forces 14 118 10 [3,1,0,0,0,9,8,6,0,0,0,5,2] [] Required := by
  refine priced 6 [(1,p 0xdb6a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step42730 : Forces 14 118 11 [3,1,0,0,0,0,8,6,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a39344f34518828c2),(2,p 0x6db294914a4113cd24418820c2),(2,p 0xd94a50f3491c318818c2)] ?_
  decide +kernel

theorem step42731 : Forces 14 118 11 [3,1,10,0,0,0,8,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step81633 : Forces 14 118 12 [3,1,0,10,0,0,8,6,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step81634 : Forces 14 118 12 [3,1,11,10,0,0,8,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step129819 : Forces 14 118 13 [3,1,0,10,11,0,8,6,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step129820 : Forces 14 118 13 [3,1,12,10,11,0,8,6,9,0,0,5,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step129821 : Forces 14 118 13 [3,1,0,10,11,12,8,6,9,0,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step129822 : Forces 14 118 13 [3,1,0,10,11,0,8,6,9,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step159062 : Forces 14 118 14 [3,1,0,10,11,0,8,6,9,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step159063 : Forces 14 118 14 [3,1,13,10,11,0,8,6,9,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step159064 : Forces 14 118 14 [3,1,0,10,11,13,8,6,9,0,12,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step159065 : Forces 14 118 14 [3,1,0,10,11,0,8,6,9,13,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step129823 : Forces 14 118 13 [3,1,0,10,11,0,8,6,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step159062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159063⟩, True.intro⟩, True.intro⟩, step159064⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159065⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81635 : Forces 14 118 12 [3,1,0,10,11,0,8,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step129819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129820⟩, True.intro⟩, True.intro⟩, step129821⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129822⟩, step129823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129824 : Forces 14 118 13 [3,1,0,10,0,11,8,6,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step129825 : Forces 14 118 13 [3,1,12,10,0,11,8,6,9,0,0,5,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step129826 : Forces 14 118 13 [3,1,0,10,12,11,8,6,9,0,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step129827 : Forces 14 118 13 [3,1,0,10,0,11,8,6,9,12,0,5,2] [] Required := by
  refine priced 10002 [(227,p 0xd9ab50d5a46ad02d6726414834618830c2),(228,p 0x366ad42d692239482c518820c2),(909,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step129828 : Forces 14 118 13 [3,1,0,10,0,11,8,6,9,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step81636 : Forces 14 118 12 [3,1,0,10,0,11,8,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step129824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129825⟩, True.intro⟩, step129826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129827⟩, step129828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81637 : Forces 14 118 12 [3,1,0,10,0,0,8,6,9,11,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x1b356a1ab48b5a09a239482c518828c2),(1,p 0xd9ab50b5a499e31482c518820c2)] ?_
  decide +kernel

theorem step129829 : Forces 14 118 13 [3,1,0,10,0,0,8,6,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step129830 : Forces 14 118 13 [3,1,12,10,0,0,8,6,9,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step129831 : Forces 14 118 13 [3,1,0,10,12,0,8,6,9,0,11,5,2] [] Required := by
  refine priced 33 [(2,p 0xd9aa48d5205a8e4c931441882c518828c2),(1,p 0x294a1e318a1c318818c2),(4,p 0xa528398c1c318818c2)] ?_
  decide +kernel

theorem step159066 : Forces 14 118 14 [3,1,0,10,0,12,8,6,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159067 : Forces 14 118 14 [3,1,13,10,0,12,8,6,9,0,11,5,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step159068 : Forces 14 118 14 [3,1,0,10,13,12,8,6,9,0,11,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step159069 : Forces 14 118 14 [3,1,0,10,0,12,8,6,9,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step129832 : Forces 14 118 13 [3,1,0,10,0,12,8,6,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step159066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159067⟩, True.intro⟩, step159068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159069⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129833 : Forces 14 118 13 [3,1,0,10,0,0,8,6,9,12,11,5,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step81638 : Forces 14 118 12 [3,1,0,10,0,0,8,6,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step129829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129830⟩, True.intro⟩, step129831⟩, step129832⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129833⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42732 : Forces 14 118 11 [3,1,0,10,0,0,8,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step81633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81634⟩, True.intro⟩, step81635⟩, step81636⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81637⟩, step81638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81639 : Forces 14 118 12 [3,1,0,0,10,0,8,6,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step81640 : Forces 14 118 12 [3,1,11,0,10,0,8,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step129834 : Forces 14 118 13 [3,1,0,11,10,0,8,6,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step129835 : Forces 14 118 13 [3,1,12,11,10,0,8,6,9,0,0,5,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step129836 : Forces 14 118 13 [3,1,0,11,10,12,8,6,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step129837 : Forces 14 118 13 [3,1,0,11,10,0,8,6,9,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step129838 : Forces 14 118 13 [3,1,0,11,10,0,8,6,9,0,12,5,2] [] Required := by
  refine priced 9999 [(833,p 0xd9aa48b520528e4c831439882c518828c2),(834,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step81641 : Forces 14 118 12 [3,1,0,11,10,0,8,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step129834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129835⟩, True.intro⟩, True.intro⟩, step129836⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129837⟩, step129838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81642 : Forces 14 118 12 [3,1,0,0,10,11,8,6,9,0,0,5,2] [] Required := by
  refine priced 10006 [(278,p 0x36d9aa48d520528e294614a29134618830c2),(278,p 0x1b6cd5246290294714a31134618830c2),(1111,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step81643 : Forces 14 118 12 [3,1,0,0,10,0,8,6,9,11,0,5,2] [] Required := by
  refine priced 9997 [(690,p 0x1b356a1ab48b5a0992628f2c518828c2),(344,p 0xd9ab50d5a4990628d2c518828c2),(345,p 0x18c60e18c4)] ?_
  decide +kernel

theorem step81644 : Forces 14 118 12 [3,1,0,0,10,0,8,6,9,0,11,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1b354916a40a51c990628f2c518828c2),(834,p 0xa52878c628b1c318818c2)] ?_
  decide +kernel

theorem step42733 : Forces 14 118 11 [3,1,0,0,10,0,8,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step81639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81640⟩, step81641⟩, True.intro⟩, step81642⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81643⟩, step81644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42734 : Forces 14 118 11 [3,1,0,0,0,10,8,6,9,0,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x36d96a48a520528e44f24418820c2),(666,p 0x1b64a52452903cd24418820c2),(667,p 0xdaa529234b1c318818c2)] ?_
  decide +kernel

theorem step42735 : Forces 14 118 11 [3,1,0,0,0,0,8,6,9,10,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x366ad42d6916b41344d2c518820c2)] ?_
  decide +kernel

theorem step42736 : Forces 14 118 11 [3,1,0,0,0,0,8,6,9,0,10,5,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step22580 : Forces 14 118 10 [3,1,0,0,0,0,8,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step42730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42731⟩, step42732⟩, step42733⟩, step42734⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42735⟩, step42736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42737 : Forces 14 118 11 [3,1,0,0,0,0,8,6,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814939344f34518828c2),(2,p 0xd9ab51529281293913cd24418820c2),(2,p 0xd5ac992940f3491c318818c2)] ?_
  decide +kernel

theorem step42738 : Forces 14 118 11 [3,1,10,0,0,0,8,6,0,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step42739 : Forces 14 118 11 [3,1,0,10,0,0,8,6,0,9,0,5,2] [] Required := by
  refine priced 10000 [(222,p 0x6cd5a8d96940a49c9a241482c518828c2),(222,p 0x6cd5a8d96940a49c9a239482c518828c2),(223,p 0x6cd5a8b94940a49c9a239482c518828c2),(444,p 0x6cd5a8a94940949c89e314824418820c2),(222,p 0x6cd5a8a94940949c89e294824418820c2)] ?_
  decide +kernel

theorem step81645 : Forces 14 118 12 [3,1,0,0,10,0,8,6,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step81646 : Forces 14 118 12 [3,1,11,0,10,0,8,6,0,9,0,5,2] [] Required := by
  refine priced 10000 [(526,p 0x366ad45ca4a0524e44831468a41852082902),(1053,p 0x366ad454a4a04a4e44731458841842082102),(1053,p 0x94a4318c)] ?_
  decide +kernel

theorem step81647 : Forces 14 118 12 [3,1,0,11,10,0,8,6,0,9,0,5,2] [] Required := by
  refine priced 10000 [(256,p 0x366ad46cb4a0524e4c831441882c518828c2),(257,p 0x366ad46cb4a0524e4c831439882c518828c2),(256,p 0x366ad45ca4a0524e44831439882c518828c2),(513,p 0x366ad454a4a04a4e447314318824418820c2)] ?_
  decide +kernel

theorem step81648 : Forces 14 118 12 [3,1,0,0,10,11,8,6,0,9,0,5,2] [] Required := by
  refine priced 9998 [(385,p 0x1b356a2e5250292712930d2c518820c2),(384,p 0x1b356a2e5250292712930d24418820c2),(769,p 0xd9ab515292812938d24418820c2)] ?_
  decide +kernel

theorem step81649 : Forces 14 118 12 [3,1,0,0,10,0,8,6,11,9,0,5,2] [] Required := by
  refine priced 9997 [(690,p 0x1b356a1ab48b5a0992628f2c518828c2),(344,p 0xd9ab50d5a4990628d2c518828c2),(345,p 0x18c60e18c4)] ?_
  decide +kernel

theorem step81650 : Forces 14 118 12 [3,1,0,0,10,0,8,6,0,9,11,5,2] [] Required := by
  refine priced 5 [(1,p 0xa94940949c88e628b24418818c2)] ?_
  decide +kernel

theorem step42740 : Forces 14 118 11 [3,1,0,0,10,0,8,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step81645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81646⟩, step81647⟩, True.intro⟩, step81648⟩, True.intro⟩, True.intro⟩, step81649⟩, True.intro⟩, step81650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42741 : Forces 14 118 11 [3,1,0,0,0,10,8,6,0,9,0,5,2] [] Required := by
  refine priced 9998 [(385,p 0x6cd5a8b94940a49c4a4c44d2c518820c2),(384,p 0x6cd5a8b94940a49c4a4c44d24418820c2),(769,p 0x366ad454a4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step42742 : Forces 14 118 11 [3,1,0,0,0,0,8,6,10,9,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x366ad42d6916b41344d2c518820c2)] ?_
  decide +kernel

theorem step42743 : Forces 14 118 11 [3,1,0,0,0,0,8,6,0,9,10,5,2] [] Required := by
  refine priced 10002 [(68,p 0x1b35281a93974d12c518828c2),(136,p 0x1b352816939344d2c518828c2),(1225,p 0x1529281293913cd24418820c2),(136,p 0x1529281293913cb24418820c2)] ?_
  decide +kernel

theorem step22581 : Forces 14 118 10 [3,1,0,0,0,0,8,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step42737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42738⟩, step42739⟩, step42740⟩, step42741⟩, True.intro⟩, True.intro⟩, step42742⟩, True.intro⟩, step42743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22582 : Forces 14 118 10 [3,1,0,0,0,0,8,6,0,0,9,5,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step22583 : Forces 14 118 10 [3,1,0,0,0,0,0,6,8,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a9055344f34518828c2),(2,p 0x1b6ca52452904d13cd24418820c2),(2,p 0x36529444f3491c318818c2)] ?_
  decide +kernel

theorem step22584 : Forces 14 118 10 [3,1,9,0,0,0,0,6,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x17294a1e6962108)] ?_
  decide +kernel

end Pure14L118
