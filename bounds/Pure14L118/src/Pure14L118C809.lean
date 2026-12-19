import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11003 : Forces 14 118 9 [1,0,7,0,4,0,0,0,0,6,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36baa990628f1883162882),(2,p 0x1b356a2aaa688e628d1083122082),(2,p 0xd5ac9a689e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step38362 : Forces 14 118 11 [1,8,7,0,4,0,0,0,0,6,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d54c831478c41852082902),(2,p 0xd9ab51555344731468841842082102),(2,p 0x1ab5934d13c63142108)] ?_
  decide +kernel

theorem step38363 : Forces 14 118 11 [1,8,7,10,4,0,0,0,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36baa99062873103186),(2,p 0xd9ab5155534473143188),(2,p 0xd5ac9a689e318a)] ?_
  decide +kernel

theorem step72669 : Forces 14 118 12 [1,8,7,0,4,10,0,0,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step72670 : Forces 14 118 12 [1,8,7,11,4,10,0,0,0,6,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step119739 : Forces 14 118 13 [1,8,7,0,4,10,11,0,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step119740 : Forces 14 118 13 [1,8,7,12,4,10,11,0,0,6,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step153735 : Forces 14 118 14 [1,8,7,0,4,10,11,12,0,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step153736 : Forces 14 118 14 [1,8,7,13,4,10,11,12,0,6,0,3,2] [] Required := by
  refine collision 0 5 5 8 33 ?_
  decide +kernel

theorem step153737 : Forces 14 118 14 [1,8,7,0,4,10,11,12,13,6,0,3,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step153738 : Forces 14 118 14 [1,8,7,0,4,10,11,12,0,6,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step119741 : Forces 14 118 13 [1,8,7,0,4,10,11,12,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step153735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153737⟩, True.intro⟩, step153738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153739 : Forces 14 118 14 [1,8,7,0,4,10,11,0,12,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step153740 : Forces 14 118 14 [1,8,7,13,4,10,11,0,12,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step153741 : Forces 14 118 14 [1,8,7,0,4,10,11,13,12,6,0,3,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step153742 : Forces 14 118 14 [1,8,7,0,4,10,11,0,12,6,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step119742 : Forces 14 118 13 [1,8,7,0,4,10,11,0,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step153739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153740⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153741⟩, True.intro⟩, True.intro⟩, step153742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119743 : Forces 14 118 13 [1,8,7,0,4,10,11,0,0,6,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step72671 : Forces 14 118 12 [1,8,7,0,4,10,11,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step119739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119740⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119741⟩, step119742⟩, True.intro⟩, step119743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119744 : Forces 14 118 13 [1,8,7,0,4,10,0,11,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step119745 : Forces 14 118 13 [1,8,7,12,4,10,0,11,0,6,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step153743 : Forces 14 118 14 [1,8,7,0,4,10,12,11,0,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step153744 : Forces 14 118 14 [1,8,7,13,4,10,12,11,0,6,0,3,2] [] Required := by
  refine collision 0 5 5 8 33 ?_
  decide +kernel

theorem step185972 : Forces 14 118 18 [1,8,7,0,4,10,12,11,13,6,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185973 : Forces 14 118 18 [1,8,7,17,4,10,12,11,13,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step185974 : Forces 14 118 18 [1,8,7,0,4,10,12,11,13,6,17,3,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step183961 : Forces 14 118 17 [1,8,7,0,4,10,12,11,13,6,0,3,2] [] Required := by
  refine splitGap ?_ step185972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178926 : Forces 14 118 16 [1,8,7,0,4,10,12,11,13,6,0,3,2] [] Required := by
  refine advance 0 3 ?_ step183961
  decide +kernel

theorem step170163 : Forces 14 118 15 [1,8,7,0,4,10,12,11,13,6,0,3,2] [] Required := by
  refine advance 1 3 ?_ step178926
  decide +kernel

theorem step153745 : Forces 14 118 14 [1,8,7,0,4,10,12,11,13,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step170163
  decide +kernel

theorem step153746 : Forces 14 118 14 [1,8,7,0,4,10,12,11,0,6,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step119746 : Forces 14 118 13 [1,8,7,0,4,10,12,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step153743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153744⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153745⟩, True.intro⟩, step153746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153747 : Forces 14 118 14 [1,8,7,0,4,10,0,11,12,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step153748 : Forces 14 118 14 [1,8,7,13,4,10,0,11,12,6,0,3,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step153749 : Forces 14 118 14 [1,8,7,0,4,10,13,11,12,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step153750 : Forces 14 118 14 [1,8,7,0,4,10,0,11,12,6,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step119747 : Forces 14 118 13 [1,8,7,0,4,10,0,11,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step153747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153748⟩, True.intro⟩, True.intro⟩, step153749⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119748 : Forces 14 118 13 [1,8,7,0,4,10,0,11,0,6,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step72672 : Forces 14 118 12 [1,8,7,0,4,10,0,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step119744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119745⟩, True.intro⟩, True.intro⟩, step119746⟩, True.intro⟩, step119747⟩, True.intro⟩, step119748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72673 : Forces 14 118 12 [1,8,7,0,4,10,0,0,11,6,0,3,2] [] Required := by
  refine priced 33 [(1,p 0x366ad4356936a94730939478c41862083102),(2,p 0x366ad435692aa90730839468c41852082902),(3,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step72674 : Forces 14 118 12 [1,8,7,0,4,10,0,0,0,6,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38364 : Forces 14 118 11 [1,8,7,0,4,10,0,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step72669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72670⟩, True.intro⟩, True.intro⟩, step72671⟩, step72672⟩, step72673⟩, True.intro⟩, step72674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72675 : Forces 14 118 12 [1,8,7,0,4,0,10,0,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step72676 : Forces 14 118 12 [1,8,7,11,4,0,10,0,0,6,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step72677 : Forces 14 118 12 [1,8,7,0,4,11,10,0,0,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step119749 : Forces 14 118 13 [1,8,7,0,4,0,10,11,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119750 : Forces 14 118 13 [1,8,7,12,4,0,10,11,0,6,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step119751 : Forces 14 118 13 [1,8,7,0,4,12,10,11,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step119752 : Forces 14 118 13 [1,8,7,0,4,0,10,11,12,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad244831468a41852082902)] ?_
  decide +kernel

theorem step119753 : Forces 14 118 13 [1,8,7,0,4,0,10,11,0,6,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step72678 : Forces 14 118 12 [1,8,7,0,4,0,10,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step119749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119750⟩, True.intro⟩, step119751⟩, True.intro⟩, True.intro⟩, step119752⟩, True.intro⟩, step119753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72679 : Forces 14 118 12 [1,8,7,0,4,0,10,0,11,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e44831468a41852082902),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step72680 : Forces 14 118 12 [1,8,7,0,4,0,10,0,0,6,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38365 : Forces 14 118 11 [1,8,7,0,4,0,10,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step72675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72676⟩, True.intro⟩, step72677⟩, True.intro⟩, step72678⟩, step72679⟩, True.intro⟩, step72680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72681 : Forces 14 118 12 [1,8,7,0,4,0,0,10,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step72682 : Forces 14 118 12 [1,8,7,11,4,0,0,10,0,6,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step72683 : Forces 14 118 12 [1,8,7,0,4,11,0,10,0,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step119754 : Forces 14 118 13 [1,8,7,0,4,0,11,10,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119755 : Forces 14 118 13 [1,8,7,12,4,0,11,10,0,6,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step119756 : Forces 14 118 13 [1,8,7,0,4,12,11,10,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step119757 : Forces 14 118 13 [1,8,7,0,4,0,11,10,12,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad244831468a41852082902)] ?_
  decide +kernel

theorem step119758 : Forces 14 118 13 [1,8,7,0,4,0,11,10,0,6,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step72684 : Forces 14 118 12 [1,8,7,0,4,0,11,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step119754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119755⟩, True.intro⟩, step119756⟩, True.intro⟩, True.intro⟩, step119757⟩, True.intro⟩, step119758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72685 : Forces 14 118 12 [1,8,7,0,4,0,0,10,11,6,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b41544831468c41852082902),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step72686 : Forces 14 118 12 [1,8,7,0,4,0,0,10,0,6,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38366 : Forces 14 118 11 [1,8,7,0,4,0,0,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step72681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72682⟩, True.intro⟩, step72683⟩, step72684⟩, True.intro⟩, step72685⟩, True.intro⟩, step72686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38367 : Forces 14 118 11 [1,8,7,0,4,0,0,0,10,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step38368 : Forces 14 118 11 [1,8,7,0,4,0,0,0,0,6,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step20666 : Forces 14 118 10 [1,8,7,0,4,0,0,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step38362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38363⟩, True.intro⟩, step38364⟩, step38365⟩, step38366⟩, step38367⟩, True.intro⟩, step38368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11004 : Forces 14 118 9 [1,8,7,0,4,0,0,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20666
  decide +kernel

theorem step11005 : Forces 14 118 9 [1,0,7,8,4,0,0,0,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d54c8314398818c3162882),(2,p 0x6cd5a8aaa9a2398a18c4122082),(2,p 0x6ad64d344f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step11006 : Forces 14 118 9 [1,0,7,0,4,8,0,0,0,6,0,3,2] [] Required := by
  refine priced 10002 [(435,p 0xd9ab51b6d528e612728f1c831a3082),(145,p 0xd9ab51b55524e610728f1883162882),(290,p 0xd9ab51555120e60e728d14830e1882),(289,p 0xd9ab5154d11ce60e728b10830e1882),(290,p 0x111ce70a1082)] ?_
  decide +kernel

theorem step20667 : Forces 14 118 10 [1,0,7,0,4,0,8,0,0,6,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f1883162882),(2,p 0xd9ab51554941c88e628d1083122082),(2,p 0x6ad64d321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step72687 : Forces 14 118 12 [1,9,7,0,4,0,8,0,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step72688 : Forces 14 118 12 [1,9,7,11,4,0,8,0,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step119759 : Forces 14 118 13 [1,9,7,0,4,11,8,0,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step119760 : Forces 14 118 13 [1,9,7,12,4,11,8,0,0,6,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step153751 : Forces 14 118 14 [1,9,7,0,4,11,8,12,0,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step153752 : Forces 14 118 14 [1,9,7,13,4,11,8,12,0,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step153753 : Forces 14 118 14 [1,9,7,0,4,11,8,12,13,6,0,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step153754 : Forces 14 118 14 [1,9,7,0,4,11,8,12,0,6,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step119761 : Forces 14 118 13 [1,9,7,0,4,11,8,12,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step153751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153752⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153753⟩, True.intro⟩, step153754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119762 : Forces 14 118 13 [1,9,7,0,4,11,8,0,12,6,0,3,2] [] Required := by
  refine priced 9999 [(741,p 0x1b356a1ab497290712830941478c41852082902),(123,p 0x1b356a1ab495290712830841478c41852082902),(247,p 0x366ad44c841c2908)] ?_
  decide +kernel

theorem step119763 : Forces 14 118 13 [1,9,7,0,4,11,8,0,0,6,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step72689 : Forces 14 118 12 [1,9,7,0,4,11,8,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step119759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119760⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119761⟩, step119762⟩, True.intro⟩, step119763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119764 : Forces 14 118 13 [1,9,7,0,4,0,8,11,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119765 : Forces 14 118 13 [1,9,7,12,4,0,8,11,0,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step119766 : Forces 14 118 13 [1,9,7,0,4,12,8,11,0,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step119767 : Forces 14 118 13 [1,9,7,0,4,0,8,11,12,6,0,3,2] [] Required := by
  refine priced 10001 [(556,p 0xd9ab50d5a45ad04c931478c41852082902),(370,p 0x6cd5a86ad24c831468a41852082902),(185,p 0xd9ab5111cc5162106)] ?_
  decide +kernel

theorem step119768 : Forces 14 118 13 [1,9,7,0,4,0,8,11,0,6,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step72690 : Forces 14 118 12 [1,9,7,0,4,0,8,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step119764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119765⟩, True.intro⟩, step119766⟩, True.intro⟩, True.intro⟩, step119767⟩, True.intro⟩, step119768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72691 : Forces 14 118 12 [1,9,7,0,4,0,8,0,11,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step72692 : Forces 14 118 12 [1,9,7,0,4,0,8,0,0,6,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38369 : Forces 14 118 11 [1,9,7,0,4,0,8,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step72687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72688⟩, True.intro⟩, step72689⟩, True.intro⟩, step72690⟩, step72691⟩, True.intro⟩, step72692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20668 : Forces 14 118 10 [1,9,7,0,4,0,8,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step38369
  decide +kernel

theorem step20669 : Forces 14 118 10 [1,0,7,9,4,0,8,0,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c8314398818c3162882),(2,p 0x366ad4555250722398a18c4122082),(2,p 0x356b26990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20670 : Forces 14 118 10 [1,0,7,0,4,9,8,0,0,6,0,3,2] [] Required := by
  refine priced 10002 [(667,p 0x6cd5a8daa520e290612828f1c83162882),(666,p 0x366ad4553210710830b10830e1882)] ?_
  decide +kernel

theorem step20671 : Forces 14 118 10 [1,0,7,0,4,0,8,9,0,6,0,3,2] [] Required := by
  refine priced 10000 [(513,p 0x6cd5a8d96940a49c990628f1883162882),(256,p 0x6cd5a8b94940a49c890628d1483162882),(513,p 0x6cd5a8a94940949c890628b14830e1882)] ?_
  decide +kernel

theorem step20672 : Forces 14 118 10 [1,0,7,0,4,0,8,0,9,6,0,3,2] [] Required := by
  refine priced 9998 [(690,p 0x6cd5a86ad25ca41c990628f1883162882),(344,p 0x6cd5a86ad254a41c990628d1483122082),(345,p 0x18c60a1082)] ?_
  decide +kernel

theorem step20673 : Forces 14 118 10 [1,0,7,0,4,0,8,0,0,6,9,3,2] [] Required := by
  refine priced 10002 [(30,p 0x1b6ca41ca92628f1c831a3082),(31,p 0x1b5ca41ca92628f1c831a3082),(427,p 0x1b54a41c990628d1883162882),(183,p 0x1954941c990628d1883162882),(183,p 0x1554941c890628b1483122082),(122,p 0x1554941c88e628b1483122082),(609,p 0x154c841c78c628910830e1882),(61,p 0x26421018c60e1882)] ?_
  decide +kernel

theorem step11007 : Forces 14 118 9 [1,0,7,0,4,0,8,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step20667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20668⟩, True.intro⟩, step20669⟩, True.intro⟩, step20670⟩, True.intro⟩, step20671⟩, step20672⟩, True.intro⟩, step20673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20674 : Forces 14 118 10 [1,0,7,0,4,0,0,8,0,6,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f1883162882),(2,p 0xd9ab51529282688e628d1083122082),(2,p 0x6ad64c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step72693 : Forces 14 118 12 [1,9,7,0,4,0,0,8,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step72694 : Forces 14 118 12 [1,9,7,11,4,0,0,8,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step119769 : Forces 14 118 13 [1,9,7,0,4,11,0,8,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step119770 : Forces 14 118 13 [1,9,7,12,4,11,0,8,0,6,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step153755 : Forces 14 118 14 [1,9,7,0,4,11,12,8,0,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step153756 : Forces 14 118 14 [1,9,7,13,4,11,12,8,0,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step153757 : Forces 14 118 14 [1,9,7,0,4,11,12,8,13,6,0,3,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step153758 : Forces 14 118 14 [1,9,7,0,4,11,12,8,0,6,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step119771 : Forces 14 118 13 [1,9,7,0,4,11,12,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step153755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153757⟩, True.intro⟩, step153758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119772 : Forces 14 118 13 [1,9,7,0,4,11,0,8,12,6,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x1b356a1ab48d5a0a94730939468c41862083102),(834,p 0x39ce)] ?_
  decide +kernel

theorem step119773 : Forces 14 118 13 [1,9,7,0,4,11,0,8,0,6,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step72695 : Forces 14 118 12 [1,9,7,0,4,11,0,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step119769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119770⟩, True.intro⟩, True.intro⟩, step119771⟩, True.intro⟩, step119772⟩, True.intro⟩, step119773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119774 : Forces 14 118 13 [1,9,7,0,4,0,11,8,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119775 : Forces 14 118 13 [1,9,7,12,4,0,11,8,0,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step119776 : Forces 14 118 13 [1,9,7,0,4,12,11,8,0,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step119777 : Forces 14 118 13 [1,9,7,0,4,0,11,8,12,6,0,3,2] [] Required := by
  refine priced 10001 [(556,p 0xd9ab50d5a45ad04c931478c41852082902),(370,p 0x6cd5a86ad24c831468a41852082902),(185,p 0xd9ab5111cc5162106)] ?_
  decide +kernel

theorem step119778 : Forces 14 118 13 [1,9,7,0,4,0,11,8,0,6,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step72696 : Forces 14 118 12 [1,9,7,0,4,0,11,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step119774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119775⟩, True.intro⟩, step119776⟩, True.intro⟩, True.intro⟩, step119777⟩, True.intro⟩, step119778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72697 : Forces 14 118 12 [1,9,7,0,4,0,0,8,11,6,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step72698 : Forces 14 118 12 [1,9,7,0,4,0,0,8,0,6,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38370 : Forces 14 118 11 [1,9,7,0,4,0,0,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step72693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72694⟩, True.intro⟩, step72695⟩, step72696⟩, True.intro⟩, step72697⟩, True.intro⟩, step72698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20675 : Forces 14 118 10 [1,9,7,0,4,0,0,8,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step38370
  decide +kernel

theorem step20676 : Forces 14 118 10 [1,0,7,9,4,0,0,8,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398818c3162882),(2,p 0x366ad454a4a09a2398a18c4122082),(2,p 0x356b264a5044f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20677 : Forces 14 118 10 [1,0,7,0,4,9,0,8,0,6,0,3,2] [] Required := by
  refine priced 10005 [(152,p 0x6cd5a8d9a941528e61472911c831a3082),(303,p 0x6cd5a8d9a941524e612728f18831a3082),(303,p 0x6cd5a8a94941320e610728d14830e1882),(454,p 0x6cd5a8a94941120e60e728d14830e1882)] ?_
  decide +kernel

theorem step20678 : Forces 14 118 10 [1,0,7,0,4,0,9,8,0,6,0,3,2] [] Required := by
  refine priced 10000 [(513,p 0x6cd5a8d96940a49c990628f1883162882),(256,p 0x6cd5a8b94940a49c890628d1483162882),(513,p 0x6cd5a8a94940949c890628b14830e1882)] ?_
  decide +kernel

theorem step20679 : Forces 14 118 10 [1,0,7,0,4,0,0,8,9,6,0,3,2] [] Required := by
  refine priced 21 [(1,p 0x6cd5a86ad231682aa92628f1883162882),(1,p 0x6cd5a86ad22d682a990628d1883162882)] ?_
  decide +kernel

theorem step20680 : Forces 14 118 10 [1,0,7,0,4,0,0,8,0,6,9,3,2] [] Required := by
  refine priced 9999 [(784,p 0x1b2d282a990628f1883162882),(196,p 0x1325282278c628b14830e1882),(393,p 0x4c94a089e318a10840e1882),(196,p 0x94a489a318a10840e1882)] ?_
  decide +kernel

theorem step11008 : Forces 14 118 9 [1,0,7,0,4,0,0,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step20674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20675⟩, True.intro⟩, step20676⟩, True.intro⟩, step20677⟩, step20678⟩, True.intro⟩, step20679⟩, True.intro⟩, step20680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11009 : Forces 14 118 9 [1,0,7,0,4,0,0,0,8,6,0,3,2] [] Required := by
  refine priced 10000 [(149,p 0xd9ab50d5a4daaa92628d1883162882),(821,p 0xd9ab50d5a4aaa990628d1883162882),(75,p 0xd9ab50d5a4aa678e628b14830e1882),(74,p 0x18b5933cd18c50e1882),(523,p 0xf18c60a1082)] ?_
  decide +kernel

theorem step11010 : Forces 14 118 9 [1,0,7,0,4,0,0,0,0,6,8,3,2] [] Required := by
  refine priced 10000 [(593,p 0x36ba6990628f1483162882),(85,p 0x2eba698e628d1483122082),(169,p 0x2eaa698e628d1083122082),(170,p 0x2e9a688e628d1083122082),(169,p 0x269a278c628b10830e1882),(424,p 0x9a689e318a14840e1882),(85,p 0x2699e318c10840a1082),(85,p 0xa1082)] ?_
  decide +kernel

theorem step4684 : Forces 14 118 8 [1,0,7,0,4,0,0,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step11003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11004⟩, True.intro⟩, step11005⟩, True.intro⟩, step11006⟩, step11007⟩, step11008⟩, step11009⟩, True.intro⟩, step11010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4685 : Forces 14 118 8 [1,0,0,7,4,0,0,0,0,6,0,3,2] [] Required := by
  refine priced 9999 [(851,p 0x1b356a36baa99062873106962882),(106,p 0x1b356a2eaa289062873106962882),(107,p 0x1b356a268a278e628631048e1882)] ?_
  decide +kernel

theorem step4686 : Forces 14 118 8 [1,0,0,0,4,7,0,0,0,6,0,3,2] [] Required := by
  refine priced 999997 [(14035,p 0x1b356a36daa51cc28e52279a3082),(24561,p 0x1b356a36daa51cc24e51e79a3082),(17544,p 0x1b356a36aaa49cc20e51e6962882),(42106,p 0x1b356a2aaa241cc1ce51a58e1882),(21052,p 0x1b356a2a9a239cc1ce51638e1882),(49123,p 0x38a1082)] ?_
  decide +kernel

theorem step11011 : Forces 14 118 9 [1,0,0,0,4,0,7,0,0,6,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36b94839320c51e6962882),(2,p 0x1b356a2aa9283911cc51a4922082),(2,p 0x356b26990838f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step38371 : Forces 14 118 11 [1,8,0,0,4,0,7,0,0,6,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step72699 : Forces 14 118 12 [1,8,10,0,4,0,7,0,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step72700 : Forces 14 118 12 [1,8,10,11,4,0,7,0,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step72701 : Forces 14 118 12 [1,8,10,0,4,11,7,0,0,6,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step72702 : Forces 14 118 12 [1,8,10,0,4,0,7,11,0,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step72703 : Forces 14 118 12 [1,8,10,0,4,0,7,0,11,6,0,3,2] [] Required := by
  refine priced 9998 [(256,p 0x366ad4356932520e54931478c41852082902),(684,p 0x366ad435692a520e4c831478a41852082902),(171,p 0x1b356a26420e3c73142908)] ?_
  decide +kernel

theorem step72704 : Forces 14 118 12 [1,8,10,0,4,0,7,0,0,6,11,3,2] [] Required := by
  refine priced 10002 [(323,p 0xdaa520e44831468a41852082902),(645,p 0x55325071e398a2c520c2104),(645,p 0x2a992838f1cc5162106),(645,p 0x2a990838f1cc5162106)] ?_
  decide +kernel

theorem step38372 : Forces 14 118 11 [1,8,10,0,4,0,7,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step72699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72700⟩, True.intro⟩, step72701⟩, True.intro⟩, step72702⟩, step72703⟩, True.intro⟩, step72704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38373 : Forces 14 118 11 [1,8,0,10,4,0,7,0,0,6,0,3,2] [] Required := by
  refine priced 10004 [(781,p 0x6cd5a8dae520e4c8314398834518828c2),(157,p 0x6cd5a8caa4a0e448314398834518828c2),(156,p 0x6cd5a8aa2420e3c7314318824318818c2)] ?_
  decide +kernel

theorem step38374 : Forces 14 118 11 [1,8,0,0,4,10,7,0,0,6,0,3,2] [] Required := by
  refine priced 4999 [(67,p 0x6cd5a8db65a0e29061482913c618830c2),(302,p 0x6cd5a8daa520e250610828f34518828c2),(67,p 0x6cd5a8aaa4a0e210610828d2c318818c2),(168,p 0x366ad4553210710830b1c318818c2)] ?_
  decide +kernel

theorem step72705 : Forces 14 118 12 [1,8,0,0,4,0,7,10,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step119779 : Forces 14 118 13 [1,8,11,0,4,0,7,10,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119780 : Forces 14 118 13 [1,8,11,12,4,0,7,10,0,6,0,3,2] [] Required := by
  refine priced 10003 [(31,p 0x6cd5a8d96940a49ca9062873103186),(550,p 0x6cd5a8d96940a49c99062873103186),(31,p 0x366ad46ca4a0524e4c83143188),(168,p 0x366ad464a4a04a4e4473143188),(321,p 0x366ad454a4a04a4e4473143188),(107,p 0xd9ab515292822398a),(31,p 0xa4a4398c),(382,p 0x318c)] ?_
  decide +kernel

theorem step119781 : Forces 14 118 13 [1,8,11,0,4,12,7,10,0,6,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step119782 : Forces 14 118 13 [1,8,11,0,4,0,7,10,12,6,0,3,2] [] Required := by
  refine priced 10001 [(556,p 0xd9ab50d5a45ad04c931478c41852082902),(370,p 0x6cd5a86ad24c831468a41852082902),(185,p 0xd9ab5111cc5162106)] ?_
  decide +kernel

theorem step119783 : Forces 14 118 13 [1,8,11,0,4,0,7,10,0,6,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step72706 : Forces 14 118 12 [1,8,11,0,4,0,7,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step119779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119780⟩, True.intro⟩, step119781⟩, True.intro⟩, True.intro⟩, step119782⟩, True.intro⟩, step119783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72707 : Forces 14 118 12 [1,8,0,11,4,0,7,10,0,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step72708 : Forces 14 118 12 [1,8,0,0,4,11,7,10,0,6,0,3,2] [] Required := by
  refine priced 10003 [(278,p 0x366ad46cd4a0524e29261492913c618830c2),(139,p 0xd9ab515292812938d2c418820c2),(972,p 0xd9ab515292812938d2c318818c2)] ?_
  decide +kernel

theorem step72709 : Forces 14 118 12 [1,8,0,0,4,0,7,10,11,6,0,3,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step72710 : Forces 14 118 12 [1,8,0,0,4,0,7,10,0,6,11,3,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step38375 : Forces 14 118 11 [1,8,0,0,4,0,7,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step72705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72706⟩, step72707⟩, True.intro⟩, step72708⟩, True.intro⟩, True.intro⟩, step72709⟩, True.intro⟩, step72710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38376 : Forces 14 118 11 [1,8,0,0,4,0,7,0,10,6,0,3,2] [] Required := by
  refine priced 10001 [(412,p 0x6cd5a86ad25ca41c992628f34518828c2),(103,p 0x6cd5a86ad25ca41c990628f34518828c2),(413,p 0x6cd5a86ad25ca41c990628f2c518828c2),(103,p 0x6cd5a85ad24c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step38377 : Forces 14 118 11 [1,8,0,0,4,0,7,0,0,6,10,3,2] [] Required := by
  refine priced 9998 [(526,p 0x1b5ca41c990628f2c518828c2),(263,p 0x1954941c890628f2c518828c2),(790,p 0x154c841c78e628b1c318818c2),(526,p 0x21081218c6)] ?_
  decide +kernel

theorem step20681 : Forces 14 118 10 [1,8,0,0,4,0,7,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step38371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38372⟩, step38373⟩, True.intro⟩, step38374⟩, True.intro⟩, step38375⟩, step38376⟩, True.intro⟩, step38377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11012 : Forces 14 118 9 [1,8,0,0,4,0,7,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20681
  decide +kernel

theorem step20682 : Forces 14 118 10 [1,0,8,0,4,0,7,0,0,6,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f1883162882),(2,p 0xd9ab51554941c88e628d1083122082),(2,p 0x6ad64d321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step72711 : Forces 14 118 12 [1,9,8,0,4,0,7,0,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step72712 : Forces 14 118 12 [1,9,8,11,4,0,7,0,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step72713 : Forces 14 118 12 [1,9,8,0,4,11,7,0,0,6,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step72714 : Forces 14 118 12 [1,9,8,0,4,0,7,11,0,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step72715 : Forces 14 118 12 [1,9,8,0,4,0,7,0,11,6,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step72716 : Forces 14 118 12 [1,9,8,0,4,0,7,0,0,6,11,3,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step38378 : Forces 14 118 11 [1,9,8,0,4,0,7,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step72711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72712⟩, True.intro⟩, step72713⟩, True.intro⟩, step72714⟩, step72715⟩, True.intro⟩, step72716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20683 : Forces 14 118 10 [1,9,8,0,4,0,7,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step38378
  decide +kernel

theorem step20684 : Forces 14 118 10 [1,0,8,9,4,0,7,0,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c8314398818c3162882),(2,p 0x366ad4555250722398a18c4122082),(2,p 0x356b26990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20685 : Forces 14 118 10 [1,0,8,0,4,9,7,0,0,6,0,3,2] [] Required := by
  refine priced 10002 [(208,p 0x6cd5a8db2520e290612828f1c831a3082),(209,p 0x6cd5a8dae520e290612828f1c831a3082),(208,p 0x6cd5a8daa520e250610828f1883162882),(625,p 0x366ad4553210710830b10830e1882),(417,p 0x1321080e1882)] ?_
  decide +kernel

theorem step20686 : Forces 14 118 10 [1,0,8,0,4,0,7,9,0,6,0,3,2] [] Required := by
  refine priced 10000 [(513,p 0x6cd5a8d96940a49c990628f1883162882),(256,p 0x6cd5a8b94940a49c890628d1483162882),(513,p 0x6cd5a8a94940949c890628b14830e1882)] ?_
  decide +kernel

theorem step20687 : Forces 14 118 10 [1,0,8,0,4,0,7,0,9,6,0,3,2] [] Required := by
  refine priced 9998 [(690,p 0x6cd5a86ad25ca41c990628f1883162882),(344,p 0x6cd5a86ad254a41c990628d1483122082),(345,p 0x18c60a1082)] ?_
  decide +kernel

theorem step20688 : Forces 14 118 10 [1,0,8,0,4,0,7,0,0,6,9,3,2] [] Required := by
  refine priced 10001 [(714,p 0x1b54a41c990628f1483162882),(357,p 0x154c941c88e628b1083122082),(358,p 0x154c941c88e628b10830e1882),(357,p 0xa1082)] ?_
  decide +kernel

theorem step11013 : Forces 14 118 9 [1,0,8,0,4,0,7,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step20682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20683⟩, True.intro⟩, step20684⟩, True.intro⟩, step20685⟩, True.intro⟩, step20686⟩, step20687⟩, True.intro⟩, step20688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11014 : Forces 14 118 9 [1,0,0,8,4,0,7,0,0,6,0,3,2] [] Required := by
  refine priced 10003 [(787,p 0xd9ab51b5ca41c99062873106962882),(224,p 0xd9ab51754941c89062873105962882),(113,p 0x6cc5a8890838631838a1082)] ?_
  decide +kernel

theorem step11015 : Forces 14 118 9 [1,0,0,0,4,8,7,0,0,6,0,3,2] [] Required := by
  refine priced 10000 [(475,p 0xd9ab51b5ca41c520c29052279a3082),(118,p 0xd9ab51b5ca41c4a0c21051e6962882),(60,p 0xd9ab51554941c420c21051a58e1882),(297,p 0x366ad455321071648e1882),(89,p 0x3662d455321071238e1882),(296,p 0x3662d455121071238e1882)] ?_
  decide +kernel

theorem step11016 : Forces 14 118 9 [1,0,0,0,4,0,7,8,0,6,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xd9ab517292814939120c51a5922082)] ?_
  decide +kernel

theorem step11017 : Forces 14 118 9 [1,0,0,0,4,0,7,0,8,6,0,3,2] [] Required := by
  refine priced 10003 [(43,p 0xd9ab50d5a4d96839528c51e7962882),(827,p 0xd9ab50d5a4b94839320c51e6962882),(130,p 0xd9ab50d5a4a94839120c51648e1882),(348,p 0x631838a1082)] ?_
  decide +kernel

theorem step11018 : Forces 14 118 9 [1,0,0,0,4,0,7,0,0,6,8,3,2] [] Required := by
  refine priced 10001 [(714,p 0x36a94839320c51e5962882),(357,p 0x2a99283911cc5164922082),(358,p 0x2a99283911cc51648e1882),(357,p 0xa1082)] ?_
  decide +kernel

theorem step4687 : Forces 14 118 8 [1,0,0,0,4,0,7,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step11011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11012⟩, step11013⟩, step11014⟩, True.intro⟩, step11015⟩, True.intro⟩, step11016⟩, step11017⟩, True.intro⟩, step11018⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
