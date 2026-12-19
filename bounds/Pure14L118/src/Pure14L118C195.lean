import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27390 : Forces 14 118 11 [1,3,0,0,5,0,8,0,0,6,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step50546 : Forces 14 118 12 [1,3,10,0,5,0,8,0,0,6,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step50547 : Forces 14 118 12 [1,3,10,11,5,0,8,0,0,6,0,7,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step89098 : Forces 14 118 13 [1,3,10,0,5,11,8,0,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step89099 : Forces 14 118 13 [1,3,10,12,5,11,8,0,0,6,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step173824 : Forces 14 118 16 [1,3,10,0,5,11,8,12,0,6,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step173825 : Forces 14 118 16 [1,3,10,15,5,11,8,12,0,6,0,7,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step184947 : Forces 14 118 18 [1,3,10,0,5,11,8,12,15,6,0,7,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184948 : Forces 14 118 18 [1,3,10,17,5,11,8,12,15,6,0,7,2] [] Required := by
  refine collision 3 6 7 10 33 ?_
  decide +kernel

theorem step184949 : Forces 14 118 18 [1,3,10,0,5,11,8,12,15,6,17,7,2] [] Required := by
  refine collision 4 7 10 12 24 ?_
  decide +kernel

theorem step180865 : Forces 14 118 17 [1,3,10,0,5,11,8,12,15,6,0,7,2] [] Required := by
  refine splitGap ?_ step184947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184948⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173826 : Forces 14 118 16 [1,3,10,0,5,11,8,12,15,6,0,7,2] [] Required := by
  refine advance 4 6 ?_ step180865
  decide +kernel

theorem step173827 : Forces 14 118 16 [1,3,10,0,5,11,8,12,0,6,15,7,2] [] Required := by
  refine collision 4 7 10 13 24 ?_
  decide +kernel

theorem step161147 : Forces 14 118 15 [1,3,10,0,5,11,8,12,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step173824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173825⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173826⟩, True.intro⟩, step173827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133997 : Forces 14 118 14 [1,3,10,0,5,11,8,12,0,6,0,7,2] [] Required := by
  refine advance 0 3 ?_ step161147
  decide +kernel

theorem step89100 : Forces 14 118 13 [1,3,10,0,5,11,8,12,0,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step133997
  decide +kernel

theorem step173828 : Forces 14 118 16 [1,3,10,0,5,11,8,0,12,6,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step173829 : Forces 14 118 16 [1,3,10,15,5,11,8,0,12,6,0,7,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step184950 : Forces 14 118 18 [1,3,10,0,5,11,8,15,12,6,0,7,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184951 : Forces 14 118 18 [1,3,10,17,5,11,8,15,12,6,0,7,2] [] Required := by
  refine collision 3 6 7 10 33 ?_
  decide +kernel

theorem step184952 : Forces 14 118 18 [1,3,10,0,5,11,8,15,12,6,17,7,2] [] Required := by
  refine collision 4 7 10 12 24 ?_
  decide +kernel

theorem step180866 : Forces 14 118 17 [1,3,10,0,5,11,8,15,12,6,0,7,2] [] Required := by
  refine splitGap ?_ step184950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184951⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173830 : Forces 14 118 16 [1,3,10,0,5,11,8,15,12,6,0,7,2] [] Required := by
  refine advance 4 6 ?_ step180866
  decide +kernel

theorem step173831 : Forces 14 118 16 [1,3,10,0,5,11,8,0,12,6,15,7,2] [] Required := by
  refine collision 4 7 10 13 24 ?_
  decide +kernel

theorem step161148 : Forces 14 118 15 [1,3,10,0,5,11,8,0,12,6,0,7,2] [] Required := by
  refine splitGap ?_ step173828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173829⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173830⟩, True.intro⟩, True.intro⟩, step173831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133998 : Forces 14 118 14 [1,3,10,0,5,11,8,0,12,6,0,7,2] [] Required := by
  refine advance 0 3 ?_ step161148
  decide +kernel

theorem step89101 : Forces 14 118 13 [1,3,10,0,5,11,8,0,12,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step133998
  decide +kernel

theorem step89102 : Forces 14 118 13 [1,3,10,0,5,11,8,0,0,6,12,7,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step50548 : Forces 14 118 12 [1,3,10,0,5,11,8,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step89098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89099⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89100⟩, step89101⟩, True.intro⟩, step89102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89103 : Forces 14 118 13 [1,3,10,0,5,0,8,11,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step89104 : Forces 14 118 13 [1,3,10,12,5,0,8,11,0,6,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step173832 : Forces 14 118 16 [1,3,10,0,5,12,8,11,0,6,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step173833 : Forces 14 118 16 [1,3,10,15,5,12,8,11,0,6,0,7,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step180867 : Forces 14 118 17 [1,3,10,0,5,12,8,11,15,6,0,7,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180868 : Forces 14 118 17 [1,3,10,16,5,12,8,11,15,6,0,7,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step180869 : Forces 14 118 17 [1,3,10,0,5,12,8,11,15,6,16,7,2] [] Required := by
  refine collision 4 7 10 13 25 ?_
  decide +kernel

theorem step173834 : Forces 14 118 16 [1,3,10,0,5,12,8,11,15,6,0,7,2] [] Required := by
  refine splitGap ?_ step180867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180868⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180870 : Forces 14 118 17 [1,3,10,0,5,12,8,11,0,6,15,7,2] [16] Required := by
  refine priced 58 [(4,p 0x1b2d2814938949878c41852082902),(2,p 0xa94940949c68841842082102),(2,p 0x4c94a02108)] ?_
  decide +kernel

theorem step180871 : Forces 14 118 17 [1,3,10,16,5,12,8,11,0,6,15,7,2] [] Required := by
  refine collision 0 4 9 13 30 ?_
  decide +kernel

theorem step180872 : Forces 14 118 17 [1,3,10,0,5,12,8,11,16,6,15,7,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step173835 : Forces 14 118 16 [1,3,10,0,5,12,8,11,0,6,15,7,2] [] Required := by
  refine splitGap ?_ step180870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161149 : Forces 14 118 15 [1,3,10,0,5,12,8,11,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step173832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173834⟩, True.intro⟩, step173835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133999 : Forces 14 118 14 [1,3,10,0,5,12,8,11,0,6,0,7,2] [] Required := by
  refine advance 0 3 ?_ step161149
  decide +kernel

theorem step89105 : Forces 14 118 13 [1,3,10,0,5,12,8,11,0,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step133999
  decide +kernel

theorem step89106 : Forces 14 118 13 [1,3,10,0,5,0,8,11,12,6,0,7,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a45ad04c831468a41852082902),(370,p 0x6cd5a85ad244831468a41852082902),(1482,p 0x318c)] ?_
  decide +kernel

theorem step89107 : Forces 14 118 13 [1,3,10,0,5,0,8,11,0,6,12,7,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step50549 : Forces 14 118 12 [1,3,10,0,5,0,8,11,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step89103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89104⟩, True.intro⟩, step89105⟩, True.intro⟩, True.intro⟩, step89106⟩, True.intro⟩, step89107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89108 : Forces 14 118 13 [1,3,10,0,5,0,8,0,11,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step89109 : Forces 14 118 13 [1,3,10,12,5,0,8,0,11,6,0,7,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step89110 : Forces 14 118 13 [1,3,10,0,5,12,8,0,11,6,0,7,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step89111 : Forces 14 118 13 [1,3,10,0,5,0,8,12,11,6,0,7,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a45ad04c831468a41852082902),(370,p 0x6cd5a85ad244831468a41852082902),(1482,p 0x318c)] ?_
  decide +kernel

theorem step89112 : Forces 14 118 13 [1,3,10,0,5,0,8,0,11,6,12,7,2] [] Required := by
  refine priced 9999 [(833,p 0x2e520e4c831468a41852082902),(278,p 0x2a4a0e44731468a41852082902),(1667,p 0x318c)] ?_
  decide +kernel

theorem step50550 : Forces 14 118 12 [1,3,10,0,5,0,8,0,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step89108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89109⟩, True.intro⟩, step89110⟩, True.intro⟩, step89111⟩, True.intro⟩, True.intro⟩, step89112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50551 : Forces 14 118 12 [1,3,10,0,5,0,8,0,0,6,11,7,2] [] Required := by
  refine priced 10001 [(455,p 0xdae520e44831468a41852082902),(454,p 0xbaa4a0e44831468a41852082902),(909,p 0xaa6420e3c73142908)] ?_
  decide +kernel

theorem step27391 : Forces 14 118 11 [1,3,10,0,5,0,8,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step50546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step50547⟩, True.intro⟩, step50548⟩, True.intro⟩, step50549⟩, step50550⟩, True.intro⟩, step50551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27392 : Forces 14 118 11 [1,3,0,10,5,0,8,0,0,6,0,7,2] [] Required := by
  refine priced 28 [(1,p 0x6cd5a8dae520e4c8314418834518828c2),(1,p 0x6cd5a8dae520e4c831439882c518828c2),(1,p 0x6cd5a8baa4a0e44831439882c518828c2)] ?_
  decide +kernel

theorem step50552 : Forces 14 118 12 [1,3,0,0,5,10,8,0,0,6,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step50553 : Forces 14 118 12 [1,3,11,0,5,10,8,0,0,6,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step50554 : Forces 14 118 12 [1,3,0,11,5,10,8,0,0,6,0,7,2] [] Required := by
  refine priced 16 [(1,p 0x366ad46d5290712830841442082c518828c2),(1,p 0xd9ab51754941c420c2c418820c2)] ?_
  decide +kernel

theorem step89113 : Forces 14 118 13 [1,3,0,0,5,10,8,11,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step89114 : Forces 14 118 13 [1,3,12,0,5,10,8,11,0,6,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step89115 : Forces 14 118 13 [1,3,0,12,5,10,8,11,0,6,0,7,2] [] Required := by
  refine priced 17 [(1,p 0x6cd5a8d96940a49c4a4c34518828c2),(1,p 0x366ad45ca4a04a4e2c418820c2)] ?_
  decide +kernel

theorem step89116 : Forces 14 118 13 [1,3,0,0,5,10,8,11,12,6,0,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step89117 : Forces 14 118 13 [1,3,0,0,5,10,8,11,0,6,12,7,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step50555 : Forces 14 118 12 [1,3,0,0,5,10,8,11,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step89113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89114⟩, step89115⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89116⟩, True.intro⟩, step89117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89118 : Forces 14 118 13 [1,3,0,0,5,10,8,0,11,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step89119 : Forces 14 118 13 [1,3,12,0,5,10,8,0,11,6,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step89120 : Forces 14 118 13 [1,3,0,12,5,10,8,0,11,6,0,7,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step89121 : Forces 14 118 13 [1,3,0,0,5,10,8,12,11,6,0,7,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step89122 : Forces 14 118 13 [1,3,0,0,5,10,8,0,11,6,12,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step50556 : Forces 14 118 12 [1,3,0,0,5,10,8,0,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step89118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89119⟩, step89120⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89121⟩, True.intro⟩, True.intro⟩, step89122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50557 : Forces 14 118 12 [1,3,0,0,5,10,8,0,0,6,11,7,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step27393 : Forces 14 118 11 [1,3,0,0,5,10,8,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step50552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50553⟩, step50554⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50555⟩, step50556⟩, True.intro⟩, step50557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50558 : Forces 14 118 12 [1,3,0,0,5,0,8,10,0,6,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step89123 : Forces 14 118 13 [1,3,11,0,5,0,8,10,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step89124 : Forces 14 118 13 [1,3,11,12,5,0,8,10,0,6,0,7,2] [] Required := by
  refine priced 10000 [(377,p 0x366ad46cc4a0524e4c83144188),(755,p 0x366ad454a4a0524e4483143188),(189,p 0x1b356a2a5250252722398a)] ?_
  decide +kernel

theorem step134000 : Forces 14 118 14 [1,3,11,0,5,12,8,10,0,6,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step134001 : Forces 14 118 14 [1,3,11,13,5,12,8,10,0,6,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step180873 : Forces 14 118 17 [1,3,11,0,5,12,8,10,13,6,0,7,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180874 : Forces 14 118 17 [1,3,11,16,5,12,8,10,13,6,0,7,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step180875 : Forces 14 118 17 [1,3,11,0,5,12,8,10,13,6,16,7,2] [] Required := by
  refine collision 4 7 10 13 25 ?_
  decide +kernel

theorem step173836 : Forces 14 118 16 [1,3,11,0,5,12,8,10,13,6,0,7,2] [] Required := by
  refine splitGap ?_ step180873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180874⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161150 : Forces 14 118 15 [1,3,11,0,5,12,8,10,13,6,0,7,2] [] Required := by
  refine advance 0 3 ?_ step173836
  decide +kernel

theorem step134002 : Forces 14 118 14 [1,3,11,0,5,12,8,10,13,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step161150
  decide +kernel

theorem step134003 : Forces 14 118 14 [1,3,11,0,5,12,8,10,0,6,13,7,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step89125 : Forces 14 118 13 [1,3,11,0,5,12,8,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step134000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134001⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134002⟩, True.intro⟩, step134003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89126 : Forces 14 118 13 [1,3,11,0,5,0,8,10,12,6,0,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step89127 : Forces 14 118 13 [1,3,11,0,5,0,8,10,0,6,12,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step50559 : Forces 14 118 12 [1,3,11,0,5,0,8,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step89123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89124⟩, True.intro⟩, step89125⟩, True.intro⟩, True.intro⟩, step89126⟩, True.intro⟩, step89127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50560 : Forces 14 118 12 [1,3,0,11,5,0,8,10,0,6,0,7,2] [] Required := by
  refine priced 10001 [(556,p 0x366ad46cb4a0524e4c831441882c518828c2),(555,p 0x366ad45ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step89128 : Forces 14 118 13 [1,3,0,0,5,11,8,10,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step89129 : Forces 14 118 13 [1,3,12,0,5,11,8,10,0,6,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step89130 : Forces 14 118 13 [1,3,0,12,5,11,8,10,0,6,0,7,2] [] Required := by
  refine priced 17 [(1,p 0x6cd5a8d96940a49c4a4c34518828c2),(1,p 0x366ad45ca4a04a4e2c418820c2)] ?_
  decide +kernel

theorem step89131 : Forces 14 118 13 [1,3,0,0,5,11,8,10,12,6,0,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step89132 : Forces 14 118 13 [1,3,0,0,5,11,8,10,0,6,12,7,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step50561 : Forces 14 118 12 [1,3,0,0,5,11,8,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step89128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89129⟩, step89130⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89131⟩, True.intro⟩, step89132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50562 : Forces 14 118 12 [1,3,0,0,5,0,8,10,11,6,0,7,2] [] Required := by
  refine priced 10003 [(526,p 0x1b356a1ab48b5a0a92628f2c518828c2),(351,p 0x1b356a1ab48b5a0990628d2c518828c2),(176,p 0xd9ab50b5a4990628d2c518828c2)] ?_
  decide +kernel

theorem step50563 : Forces 14 118 12 [1,3,0,0,5,0,8,10,0,6,11,7,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step27394 : Forces 14 118 11 [1,3,0,0,5,0,8,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step50558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50559⟩, step50560⟩, True.intro⟩, step50561⟩, True.intro⟩, True.intro⟩, step50562⟩, True.intro⟩, step50563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50564 : Forces 14 118 12 [1,3,0,0,5,0,8,0,10,6,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step89133 : Forces 14 118 13 [1,3,11,0,5,0,8,0,10,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step89134 : Forces 14 118 13 [1,3,11,12,5,0,8,0,10,6,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step134004 : Forces 14 118 14 [1,3,11,0,5,12,8,0,10,6,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step134005 : Forces 14 118 14 [1,3,11,13,5,12,8,0,10,6,0,7,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step134006 : Forces 14 118 14 [1,3,11,0,5,12,8,13,10,6,0,7,2] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab48b5a078c41852082902),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step134007 : Forces 14 118 14 [1,3,11,0,5,12,8,0,10,6,13,7,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step89135 : Forces 14 118 13 [1,3,11,0,5,12,8,0,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step134004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134005⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134006⟩, True.intro⟩, True.intro⟩, step134007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89136 : Forces 14 118 13 [1,3,11,0,5,0,8,12,10,6,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831468a41852082902)] ?_
  decide +kernel

theorem step89137 : Forces 14 118 13 [1,3,11,0,5,0,8,0,10,6,12,7,2] [] Required := by
  refine priced 9999 [(833,p 0x2e520e4c831468a41852082902),(278,p 0x2a4a0e44731468a41852082902),(1667,p 0x318c)] ?_
  decide +kernel

theorem step50565 : Forces 14 118 12 [1,3,11,0,5,0,8,0,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step89133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89134⟩, True.intro⟩, step89135⟩, True.intro⟩, step89136⟩, True.intro⟩, True.intro⟩, step89137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50566 : Forces 14 118 12 [1,3,0,11,5,0,8,0,10,6,0,7,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step50567 : Forces 14 118 12 [1,3,0,0,5,11,8,0,10,6,0,7,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step50568 : Forces 14 118 12 [1,3,0,0,5,0,8,11,10,6,0,7,2] [] Required := by
  refine priced 10003 [(526,p 0x1b356a1ab48b5a0a92628f2c518828c2),(351,p 0x1b356a1ab48b5a0990628d2c518828c2),(176,p 0xd9ab50b5a4990628d2c518828c2)] ?_
  decide +kernel

theorem step50569 : Forces 14 118 12 [1,3,0,0,5,0,8,0,10,6,11,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step27395 : Forces 14 118 11 [1,3,0,0,5,0,8,0,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step50564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50565⟩, step50566⟩, True.intro⟩, step50567⟩, True.intro⟩, step50568⟩, True.intro⟩, True.intro⟩, step50569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27396 : Forces 14 118 11 [1,3,0,0,5,0,8,0,0,6,10,7,2] [] Required := by
  refine priced 10000 [(833,p 0x1b54a41c890628f2c518828c2),(834,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step14362 : Forces 14 118 10 [1,3,0,0,5,0,8,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step27390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27391⟩, step27392⟩, True.intro⟩, step27393⟩, True.intro⟩, step27394⟩, step27395⟩, True.intro⟩, step27396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6874 : Forces 14 118 9 [1,3,0,0,5,0,8,0,0,6,0,7,2] [] Required := by
  refine advance 11 13 ?_ step14362
  decide +kernel

theorem step27397 : Forces 14 118 11 [1,3,0,0,5,0,0,8,0,6,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step50570 : Forces 14 118 12 [1,3,10,0,5,0,0,8,0,6,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step50571 : Forces 14 118 12 [1,3,10,11,5,0,0,8,0,6,0,7,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step89138 : Forces 14 118 13 [1,3,10,0,5,11,0,8,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step89139 : Forces 14 118 13 [1,3,10,12,5,11,0,8,0,6,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step173837 : Forces 14 118 16 [1,3,10,0,5,11,12,8,0,6,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step173838 : Forces 14 118 16 [1,3,10,15,5,11,12,8,0,6,0,7,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step173839 : Forces 14 118 16 [1,3,10,0,5,11,12,8,15,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step173840 : Forces 14 118 16 [1,3,10,0,5,11,12,8,0,6,15,7,2] [] Required := by
  refine collision 4 7 9 12 28 ?_
  decide +kernel

theorem step161151 : Forces 14 118 15 [1,3,10,0,5,11,12,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step173837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173838⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173839⟩, True.intro⟩, step173840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134008 : Forces 14 118 14 [1,3,10,0,5,11,12,8,0,6,0,7,2] [] Required := by
  refine advance 0 3 ?_ step161151
  decide +kernel

theorem step89140 : Forces 14 118 13 [1,3,10,0,5,11,12,8,0,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step134008
  decide +kernel

theorem step89141 : Forces 14 118 13 [1,3,10,0,5,11,0,8,12,6,0,7,2] [] Required := by
  refine priced 10005 [(435,p 0x1b356a1ab48d5a0a94730939478c41862083102),(435,p 0x1b356a1ab48c5a0a92730839468c41852082902),(869,p 0x39ce)] ?_
  decide +kernel

theorem step89142 : Forces 14 118 13 [1,3,10,0,5,11,0,8,0,6,12,7,2] [] Required := by
  refine priced 10002 [(455,p 0x64b4a0990730839468a41852082902),(454,p 0x5ca4a0890730839468a41842082102),(1364,p 0x2a4a504473982908)] ?_
  decide +kernel

theorem step50572 : Forces 14 118 12 [1,3,10,0,5,11,0,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step89138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89139⟩, True.intro⟩, True.intro⟩, step89140⟩, True.intro⟩, step89141⟩, True.intro⟩, step89142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89143 : Forces 14 118 13 [1,3,10,0,5,0,11,8,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step89144 : Forces 14 118 13 [1,3,10,12,5,0,11,8,0,6,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step173841 : Forces 14 118 16 [1,3,10,0,5,12,11,8,0,6,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step173842 : Forces 14 118 16 [1,3,10,15,5,12,11,8,0,6,0,7,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step173843 : Forces 14 118 16 [1,3,10,0,5,12,11,8,15,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step173844 : Forces 14 118 16 [1,3,10,0,5,12,11,8,0,6,15,7,2] [] Required := by
  refine collision 4 7 9 12 28 ?_
  decide +kernel

theorem step161152 : Forces 14 118 15 [1,3,10,0,5,12,11,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step173841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173842⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173843⟩, True.intro⟩, step173844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134009 : Forces 14 118 14 [1,3,10,0,5,12,11,8,0,6,0,7,2] [] Required := by
  refine advance 0 3 ?_ step161152
  decide +kernel

theorem step89145 : Forces 14 118 13 [1,3,10,0,5,12,11,8,0,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step134009
  decide +kernel

theorem step89146 : Forces 14 118 13 [1,3,10,0,5,0,11,8,12,6,0,7,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a45ad04c831468a41852082902),(370,p 0x6cd5a85ad244831468a41852082902),(1482,p 0x318c)] ?_
  decide +kernel

theorem step89147 : Forces 14 118 13 [1,3,10,0,5,0,11,8,0,6,12,7,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step50573 : Forces 14 118 12 [1,3,10,0,5,0,11,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step89143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89144⟩, True.intro⟩, step89145⟩, True.intro⟩, True.intro⟩, step89146⟩, True.intro⟩, step89147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50574 : Forces 14 118 12 [1,3,10,0,5,0,0,8,11,6,0,7,2] [] Required := by
  refine priced 10004 [(244,p 0x366ad435691ab41554931478c41862083102),(244,p 0x366ad4356918b4154c831468c41852082902),(488,p 0x366ad4316916b4154c831468a41852082902),(487,p 0x1e318c)] ?_
  decide +kernel

theorem step50575 : Forces 14 118 12 [1,3,10,0,5,0,0,8,0,6,11,7,2] [] Required := by
  refine priced 10000 [(909,p 0xb94941344831468a41852082902),(1364,p 0xa9294113463142108),(454,p 0x1294913463142108)] ?_
  decide +kernel

theorem step27398 : Forces 14 118 11 [1,3,10,0,5,0,0,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step50570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step50571⟩, True.intro⟩, step50572⟩, step50573⟩, True.intro⟩, step50574⟩, True.intro⟩, step50575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27399 : Forces 14 118 11 [1,3,0,10,5,0,0,8,0,6,0,7,2] [] Required := by
  refine priced 10003 [(171,p 0x6cd5a8d9a94154c8314418834618830c2),(256,p 0x6cd5a8d9694154c8314418834518828c2),(342,p 0x6cd5a8d96941544831439882c518828c2),(257,p 0x6cd5a8b94941344831439882c518828c2),(171,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step50576 : Forces 14 118 12 [1,3,0,0,5,10,0,8,0,6,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step50577 : Forces 14 118 12 [1,3,11,0,5,10,0,8,0,6,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step50578 : Forces 14 118 12 [1,3,0,11,5,10,0,8,0,6,0,7,2] [] Required := by
  refine priced 9997 [(833,p 0x366ad46cc4a0a92730839441c834618830c2),(834,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step89148 : Forces 14 118 13 [1,3,0,0,5,10,11,8,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step89149 : Forces 14 118 13 [1,3,12,0,5,10,11,8,0,6,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step89150 : Forces 14 118 13 [1,3,0,12,5,10,11,8,0,6,0,7,2] [] Required := by
  refine priced 17 [(1,p 0x6cd5a8d96940a49c4a4c34518828c2),(1,p 0x366ad45ca4a04a4e2c418820c2)] ?_
  decide +kernel

theorem step89151 : Forces 14 118 13 [1,3,0,0,5,10,11,8,12,6,0,7,2] [] Required := by
  refine collision 4 7 7 10 26 ?_
  decide +kernel

theorem step89152 : Forces 14 118 13 [1,3,0,0,5,10,11,8,0,6,12,7,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step50579 : Forces 14 118 12 [1,3,0,0,5,10,11,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step89148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89149⟩, step89150⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89151⟩, True.intro⟩, step89152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50580 : Forces 14 118 12 [1,3,0,0,5,10,0,8,11,6,0,7,2] [] Required := by
  refine priced 9998 [(308,p 0x366ad435691ab41728e614728f34618830c2),(461,p 0x366ad435691ab41528e612728f34618830c2),(154,p 0xb5ac39ce1c318818c2),(308,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step89153 : Forces 14 118 13 [1,3,0,0,5,10,0,8,0,6,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step89154 : Forces 14 118 13 [1,3,12,0,5,10,0,8,0,6,11,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step89155 : Forces 14 118 13 [1,3,0,12,5,10,0,8,0,6,11,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step89156 : Forces 14 118 13 [1,3,0,0,5,10,12,8,0,6,11,7,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step89157 : Forces 14 118 13 [1,3,0,0,5,10,0,8,12,6,11,7,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step50581 : Forces 14 118 12 [1,3,0,0,5,10,0,8,0,6,11,7,2] [] Required := by
  refine splitGap ?_ step89153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89154⟩, step89155⟩, True.intro⟩, True.intro⟩, step89156⟩, True.intro⟩, step89157⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27400 : Forces 14 118 11 [1,3,0,0,5,10,0,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step50576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50577⟩, step50578⟩, True.intro⟩, True.intro⟩, step50579⟩, True.intro⟩, step50580⟩, True.intro⟩, step50581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50582 : Forces 14 118 12 [1,3,0,0,5,0,10,8,0,6,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step89158 : Forces 14 118 13 [1,3,11,0,5,0,10,8,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step89159 : Forces 14 118 13 [1,3,11,12,5,0,10,8,0,6,0,7,2] [] Required := by
  refine priced 10000 [(377,p 0x366ad46cc4a0524e4c83144188),(755,p 0x366ad454a4a0524e4483143188),(189,p 0x1b356a2a5250252722398a)] ?_
  decide +kernel

theorem step134010 : Forces 14 118 14 [1,3,11,0,5,12,10,8,0,6,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step134011 : Forces 14 118 14 [1,3,11,13,5,12,10,8,0,6,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step134012 : Forces 14 118 14 [1,3,11,0,5,12,10,8,13,6,0,7,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step134013 : Forces 14 118 14 [1,3,11,0,5,12,10,8,0,6,13,7,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step89160 : Forces 14 118 13 [1,3,11,0,5,12,10,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step134010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134011⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134012⟩, True.intro⟩, step134013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89161 : Forces 14 118 13 [1,3,11,0,5,0,10,8,12,6,0,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step89162 : Forces 14 118 13 [1,3,11,0,5,0,10,8,0,6,12,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step50583 : Forces 14 118 12 [1,3,11,0,5,0,10,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step89158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89159⟩, True.intro⟩, step89160⟩, True.intro⟩, True.intro⟩, step89161⟩, True.intro⟩, step89162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50584 : Forces 14 118 12 [1,3,0,11,5,0,10,8,0,6,0,7,2] [] Required := by
  refine priced 10001 [(556,p 0x366ad46cb4a0524e4c831441882c518828c2),(555,p 0x366ad45ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step89163 : Forces 14 118 13 [1,3,0,0,5,11,10,8,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step89164 : Forces 14 118 13 [1,3,12,0,5,11,10,8,0,6,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step89165 : Forces 14 118 13 [1,3,0,12,5,11,10,8,0,6,0,7,2] [] Required := by
  refine priced 17 [(1,p 0x6cd5a8d96940a49c4a4c34518828c2),(1,p 0x366ad45ca4a04a4e2c418820c2)] ?_
  decide +kernel

theorem step89166 : Forces 14 118 13 [1,3,0,0,5,11,10,8,12,6,0,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step89167 : Forces 14 118 13 [1,3,0,0,5,11,10,8,0,6,12,7,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step50585 : Forces 14 118 12 [1,3,0,0,5,11,10,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step89163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89164⟩, step89165⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89166⟩, True.intro⟩, step89167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50586 : Forces 14 118 12 [1,3,0,0,5,0,10,8,11,6,0,7,2] [] Required := by
  refine priced 10003 [(526,p 0x1b356a1ab48b5a0a92628f2c518828c2),(351,p 0x1b356a1ab48b5a0990628d2c518828c2),(176,p 0xd9ab50b5a4990628d2c518828c2)] ?_
  decide +kernel

theorem step50587 : Forces 14 118 12 [1,3,0,0,5,0,10,8,0,6,11,7,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step27401 : Forces 14 118 11 [1,3,0,0,5,0,10,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step50582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50583⟩, step50584⟩, True.intro⟩, step50585⟩, True.intro⟩, True.intro⟩, step50586⟩, True.intro⟩, step50587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27402 : Forces 14 118 11 [1,3,0,0,5,0,0,8,10,6,0,7,2] [] Required := by
  refine priced 9999 [(253,p 0x6cd5a86ad235682ea94629134618830c2),(63,p 0x6cd5a86ad235682aa92628f34518828c2),(127,p 0x6cd5a86ad235682a990628f34518828c2),(190,p 0x6cd5a86ad22d682a990628f34518828c2),(253,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step27403 : Forces 14 118 11 [1,3,0,0,5,0,0,8,0,6,10,7,2] [] Required := by
  refine priced 10001 [(625,p 0x1b2d282a890628f2c518828c2),(208,p 0x17292826890628d2c518828c2),(209,p 0x1525282288e628d1c318818c2),(625,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step14363 : Forces 14 118 10 [1,3,0,0,5,0,0,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step27397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27398⟩, step27399⟩, True.intro⟩, step27400⟩, step27401⟩, True.intro⟩, step27402⟩, True.intro⟩, step27403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6875 : Forces 14 118 9 [1,3,0,0,5,0,0,8,0,6,0,7,2] [] Required := by
  refine advance 11 13 ?_ step14363
  decide +kernel

theorem step6876 : Forces 14 118 9 [1,3,0,0,5,0,0,0,8,6,0,7,2] [] Required := by
  refine priced 5001 [(38,p 0xd9ab50d5a4daea94628f34618830c2),(332,p 0xd9ab50d5a4baa990628f34518828c2),(95,p 0xd9ab50d5a4baa990628d2c518828c2),(57,p 0x192d6a2279e318a1c318818c2),(66,p 0xb5ac89e318c1c318818c2),(114,p 0x1e318c)] ?_
  decide +kernel

theorem step6877 : Forces 14 118 9 [1,3,0,0,5,0,0,0,0,6,8,7,2] [] Required := by
  refine priced 33 [(3,p 0x36baa890628f2c518828c2),(1,p 0x269a278c628b1c318818c2),(1,p 0x268a278c62891c318818c2)] ?_
  decide +kernel

theorem step3057 : Forces 14 118 8 [1,3,0,0,5,0,0,0,0,0,6,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6cd62cdb6baa990628f34518828c2),(2,p 0x6cd62cdaaaa688e628d24418820c2),(2,p 0x6cd62caa69a278c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step3058 : Forces 14 118 8 [1,3,7,0,5,0,0,0,0,0,6,0,2] [] Required := by
  refine priced 9999 [(333,p 0x366b166db5d54c831478c41852082902),(667,p 0x366b166d755344831468a41852082902),(333,p 0x366b165d34d13c63142108),(1000,p 0xd630aa689e318c)] ?_
  decide +kernel

theorem step3059 : Forces 14 118 8 [1,3,0,7,5,0,0,0,0,0,6,0,2] [] Required := by
  refine priced 10000 [(92,p 0x366b166db5d54c9314418834618830c2),(642,p 0x366b166db5d54c8314398834518828c2),(275,p 0x366b166d755344831439882c518828c2),(92,p 0x358c2689e318c),(92,p 0xd6309a239ce),(91,p 0x358c2239ce)] ?_
  decide +kernel

theorem step6878 : Forces 14 118 9 [1,3,0,0,5,7,0,0,0,0,6,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166db5d524e610728f34518828c2),(2,p 0x366b166d555320e60e728d24418820c2),(2,p 0x1b358b2a9a688e73091c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step6879 : Forces 14 118 9 [1,3,8,0,5,7,0,0,0,0,6,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step6880 : Forces 14 118 9 [1,3,0,8,5,7,0,0,0,0,6,0,2] [] Required := by
  refine priced 10002 [(161,p 0x1b358b36daea92730839441c834618830c2),(645,p 0x1b358b36daea92730839439c834518828c2),(162,p 0x1b358b36baa992730839439c834518828c2),(322,p 0x358c2239ce)] ?_
  decide +kernel

theorem step6881 : Forces 14 118 9 [1,3,0,0,5,7,8,0,0,0,6,0,2] [] Required := by
  refine priced 9998 [(455,p 0x1b358b36dae520e250612829134618830c2),(64,p 0x1b358b36dae520e250610828f34518828c2),(65,p 0x1b358b36ba64a0e210610828d24318818c2),(130,p 0xd9ac59b553210710830d24318818c2),(65,p 0xd9ac59b553210710830d1c318818c2),(779,p 0x6cd62cbaa990838b1c318818c2),(195,p 0x6cd62cbaa890838b1c318818c2),(195,p 0xd6304a52)] ?_
  decide +kernel

theorem step6882 : Forces 14 118 9 [1,3,0,0,5,7,0,8,0,0,6,0,2] [] Required := by
  refine priced 10005 [(563,p 0x1b358b36d9a941524e612729134618830c2),(62,p 0x1b358b36b94941120e610728d2c418820c2),(125,p 0x1b358b36a9294111ce60e728b1c318818c2),(625,p 0xd9ac5974c94a088e730b1c318818c2),(156,p 0x366b165c94a488e73091c318818c2),(32,p 0xd9ac59725290e73891c318818c2)] ?_
  decide +kernel

theorem step6883 : Forces 14 118 9 [1,3,0,0,5,7,0,0,8,0,6,0,2] [] Required := by
  refine priced 10000 [(308,p 0x1b358b366a9265524e612728f34618830c2),(154,p 0x1b358b366a925d524e612728f34618830c2),(307,p 0x1b358b366a925d524e612728f34518828c2),(154,p 0x1b358b2e5a924d11ce60e728b1c318818c2),(154,p 0x1b358b2e52924d11ce60e72891c318818c2),(154,p 0x366b16294a2678e73091c318818c2)] ?_
  decide +kernel

theorem step6884 : Forces 14 118 9 [1,3,0,0,5,7,0,0,0,8,6,0,2] [] Required := by
  refine priced 10002 [(263,p 0x1b358b1ac51b5d524e610729134618830c2),(351,p 0x1b358b1ac51b5d524e610728f34518828c2),(439,p 0x1b358b1ac51755120e60e728d24318818c2),(351,p 0x1b358b1ac5154d11ce60e728b1c318818c2),(175,p 0xd63042101c318818c2)] ?_
  decide +kernel

theorem step14364 : Forces 14 118 10 [1,3,0,0,5,7,0,0,0,0,6,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6db5d524e610728f34518828c2),(2,p 0x6d555320e60e728d24418820c2),(2,p 0x2a9a688e73091c318818c2)] ?_
  decide +kernel

theorem step14365 : Forces 14 118 10 [1,3,9,0,5,7,0,0,0,0,6,8,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step14366 : Forces 14 118 10 [1,3,0,9,5,7,0,0,0,0,6,8,2] [] Required := by
  refine collision 3 5 10 12 14 ?_
  decide +kernel

theorem step14367 : Forces 14 118 10 [1,3,0,0,5,7,9,0,0,0,6,8,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step14368 : Forces 14 118 10 [1,3,0,0,5,7,0,9,0,0,6,8,2] [] Required := by
  refine priced 10005 [(556,p 0x36d9a941524e612729134618830c2),(185,p 0x36a92941120e60e728d1c318818c2),(740,p 0x174c94a088e730b1c318818c2),(186,p 0x1725290e73891c318818c2)] ?_
  decide +kernel

theorem step14369 : Forces 14 118 10 [1,3,0,0,5,7,0,0,9,0,6,8,2] [] Required := by
  refine priced 10003 [(333,p 0x366a926d524e612728f34618830c2),(334,p 0x366a925d524e612728f34618830c2),(666,p 0x2e52924d11ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step14370 : Forces 14 118 10 [1,3,0,0,5,7,0,0,0,9,6,8,2] [] Required := by
  refine priced 10001 [(217,p 0x1b6d524e610728f34618830c2),(218,p 0x1b5d320e610728f34518828c2),(1304,p 0x154d11ce60e728d1c318818c2),(435,p 0xaa678e730b1c318818c2),(869,p 0x4210)] ?_
  decide +kernel

theorem step6885 : Forces 14 118 9 [1,3,0,0,5,7,0,0,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step14364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14365⟩, step14366⟩, True.intro⟩, True.intro⟩, step14367⟩, step14368⟩, step14369⟩, step14370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3060 : Forces 14 118 8 [1,3,0,0,5,7,0,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step6878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6879⟩, step6880⟩, True.intro⟩, True.intro⟩, step6881⟩, step6882⟩, step6883⟩, step6884⟩, True.intro⟩, step6885⟩, True.intro⟩
  decide +kernel

end Pure14L118
