import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40768 : Forces 13 101 9 [1,4,0,0,6,0,0,7,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step84681 : Forces 13 101 10 [1,4,8,0,6,0,0,7,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step84682 : Forces 13 101 10 [1,4,8,9,6,0,0,7,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step145812 : Forces 13 101 11 [1,4,8,0,6,9,0,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step145813 : Forces 13 101 11 [1,4,8,10,6,9,0,7,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step224602 : Forces 13 101 12 [1,4,8,0,6,9,10,7,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step224603 : Forces 13 101 12 [1,4,8,11,6,9,10,7,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step224604 : Forces 13 101 12 [1,4,8,0,6,9,10,7,11,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step224605 : Forces 13 101 12 [1,4,8,0,6,9,10,7,0,3,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step145814 : Forces 13 101 11 [1,4,8,0,6,9,10,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step224602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step224603⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224604⟩, True.intro⟩, step224605⟩, True.intro⟩
  decide +kernel

theorem step145815 : Forces 13 101 11 [1,4,8,0,6,9,0,7,10,3,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step145816 : Forces 13 101 11 [1,4,8,0,6,9,0,7,0,3,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step84683 : Forces 13 101 10 [1,4,8,0,6,9,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step145812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145813⟩, True.intro⟩, True.intro⟩, step145814⟩, True.intro⟩, step145815⟩, True.intro⟩, step145816⟩, True.intro⟩
  decide +kernel

theorem step145817 : Forces 13 101 11 [1,4,8,0,6,0,9,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step145818 : Forces 13 101 11 [1,4,8,10,6,0,9,7,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step145819 : Forces 13 101 11 [1,4,8,0,6,10,9,7,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step145820 : Forces 13 101 11 [1,4,8,0,6,0,9,7,10,3,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step145821 : Forces 13 101 11 [1,4,8,0,6,0,9,7,0,3,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step84684 : Forces 13 101 10 [1,4,8,0,6,0,9,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step145817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145818⟩, True.intro⟩, step145819⟩, True.intro⟩, True.intro⟩, step145820⟩, True.intro⟩, step145821⟩, True.intro⟩
  decide +kernel

theorem step84685 : Forces 13 101 10 [1,4,8,0,6,0,0,7,9,3,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step84686 : Forces 13 101 10 [1,4,8,0,6,0,0,7,0,3,9,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step40769 : Forces 13 101 9 [1,4,8,0,6,0,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step84681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84682⟩, True.intro⟩, step84683⟩, step84684⟩, True.intro⟩, step84685⟩, True.intro⟩, step84686⟩, True.intro⟩
  decide +kernel

theorem step84687 : Forces 13 101 10 [1,4,0,8,6,0,0,7,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step84688 : Forces 13 101 10 [1,4,9,8,6,0,0,7,0,3,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step145822 : Forces 13 101 11 [1,4,0,8,6,9,0,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step145823 : Forces 13 101 11 [1,4,10,8,6,9,0,7,0,3,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step224606 : Forces 13 101 12 [1,4,0,8,6,9,10,7,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224607 : Forces 13 101 12 [1,4,11,8,6,9,10,7,0,3,0,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step224608 : Forces 13 101 12 [1,4,0,8,6,9,10,7,11,3,0,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step224609 : Forces 13 101 12 [1,4,0,8,6,9,10,7,0,3,11,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step145824 : Forces 13 101 11 [1,4,0,8,6,9,10,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step224606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224607⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224608⟩, True.intro⟩, step224609⟩, True.intro⟩
  decide +kernel

theorem step145825 : Forces 13 101 11 [1,4,0,8,6,9,0,7,10,3,0,2] [] Required := by
  refine priced 10000 [(882,p 0x19316a18b48c5a0a92730839439c834518828c2),(294,p 0x3262d431692239cc24318818c2),(295,p 0x64c5a839ce)] ?_
  decide +kernel

theorem step145826 : Forces 13 101 11 [1,4,0,8,6,9,0,7,0,3,10,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step84689 : Forces 13 101 10 [1,4,0,8,6,9,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step145822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145823⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145824⟩, True.intro⟩, step145825⟩, True.intro⟩, step145826⟩, True.intro⟩
  decide +kernel

theorem step145827 : Forces 13 101 11 [1,4,0,8,6,0,9,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step145828 : Forces 13 101 11 [1,4,10,8,6,0,9,7,0,3,0,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step145829 : Forces 13 101 11 [1,4,0,8,6,10,9,7,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step145830 : Forces 13 101 11 [1,4,0,8,6,0,9,7,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step224610 : Forces 13 101 12 [1,4,0,8,6,0,9,7,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step224611 : Forces 13 101 12 [1,4,11,8,6,0,9,7,0,3,10,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step450780 : Forces 13 101 19 [1,4,0,8,6,11,9,7,0,3,10,2] [18] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450781 : Forces 13 101 19 [1,4,18,8,6,11,9,7,0,3,10,2] [] Required := by
  refine collision 2 4 4 7 26 ?_
  decide +kernel

theorem step450782 : Forces 13 101 19 [1,4,0,8,6,11,9,7,18,3,10,2] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step450210 : Forces 13 101 18 [1,4,0,8,6,11,9,7,0,3,10,2] [] Required := by
  refine splitGap ?_ step450780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450781⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448075 : Forces 13 101 17 [1,4,0,8,6,11,9,7,0,3,10,2] [] Required := by
  refine advance 4 6 ?_ step450210
  decide +kernel

theorem step440949 : Forces 13 101 16 [1,4,0,8,6,11,9,7,0,3,10,2] [] Required := by
  refine advance 6 8 ?_ step448075
  decide +kernel

theorem step423762 : Forces 13 101 15 [1,4,0,8,6,11,9,7,0,3,10,2] [] Required := by
  refine advance 9 12 ?_ step440949
  decide +kernel

theorem step387042 : Forces 13 101 14 [1,4,0,8,6,11,9,7,0,3,10,2] [] Required := by
  refine advance 3 5 ?_ step423762
  decide +kernel

theorem step318041 : Forces 13 101 13 [1,4,0,8,6,11,9,7,0,3,10,2] [] Required := by
  refine advance 9 11 ?_ step387042
  decide +kernel

theorem step224612 : Forces 13 101 12 [1,4,0,8,6,11,9,7,0,3,10,2] [] Required := by
  refine advance 10 12 ?_ step318041
  decide +kernel

theorem step224613 : Forces 13 101 12 [1,4,0,8,6,0,9,7,11,3,10,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step145831 : Forces 13 101 11 [1,4,0,8,6,0,9,7,0,3,10,2] [] Required := by
  refine splitGap ?_ step224610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224611⟩, True.intro⟩, True.intro⟩, step224612⟩, True.intro⟩, True.intro⟩, step224613⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84690 : Forces 13 101 10 [1,4,0,8,6,0,9,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step145827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145828⟩, True.intro⟩, True.intro⟩, step145829⟩, True.intro⟩, True.intro⟩, step145830⟩, True.intro⟩, step145831⟩, True.intro⟩
  decide +kernel

theorem step84691 : Forces 13 101 10 [1,4,0,8,6,0,0,7,9,3,0,2] [] Required := by
  refine priced 9998 [(1034,p 0x3262d4316918b41544831439882c518828c2),(173,p 0x19316a18b4913c6314318824318818c2),(172,p 0x64c5a879a318a)] ?_
  decide +kernel

theorem step84692 : Forces 13 101 10 [1,4,0,8,6,0,0,7,0,3,9,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step40770 : Forces 13 101 9 [1,4,0,8,6,0,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step84687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84688⟩, True.intro⟩, True.intro⟩, step84689⟩, step84690⟩, True.intro⟩, step84691⟩, True.intro⟩, step84692⟩, True.intro⟩
  decide +kernel

theorem step84693 : Forces 13 101 10 [1,4,0,0,6,8,0,7,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step84694 : Forces 13 101 10 [1,4,9,0,6,8,0,7,0,3,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step145832 : Forces 13 101 11 [1,4,0,9,6,8,0,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step145833 : Forces 13 101 11 [1,4,10,9,6,8,0,7,0,3,0,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step224614 : Forces 13 101 12 [1,4,0,9,6,8,10,7,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224615 : Forces 13 101 12 [1,4,11,9,6,8,10,7,0,3,0,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step224616 : Forces 13 101 12 [1,4,0,9,6,8,10,7,11,3,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step224617 : Forces 13 101 12 [1,4,0,9,6,8,10,7,0,3,11,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step145834 : Forces 13 101 11 [1,4,0,9,6,8,10,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step224614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224615⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224616⟩, True.intro⟩, step224617⟩, True.intro⟩
  decide +kernel

theorem step145835 : Forces 13 101 11 [1,4,0,9,6,8,0,7,10,3,0,2] [] Required := by
  refine priced 10000 [(882,p 0x19316a18b48c5a0a92730839439c834518828c2),(294,p 0x3262d431692239cc24318818c2),(295,p 0x64c5a839ce)] ?_
  decide +kernel

theorem step145836 : Forces 13 101 11 [1,4,0,9,6,8,0,7,0,3,10,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step84695 : Forces 13 101 10 [1,4,0,9,6,8,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step145832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145833⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145834⟩, True.intro⟩, step145835⟩, True.intro⟩, step145836⟩, True.intro⟩
  decide +kernel

theorem step145837 : Forces 13 101 11 [1,4,0,0,6,8,9,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step145838 : Forces 13 101 11 [1,4,10,0,6,8,9,7,0,3,0,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step145839 : Forces 13 101 11 [1,4,0,10,6,8,9,7,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step145840 : Forces 13 101 11 [1,4,0,0,6,8,9,7,10,3,0,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step224618 : Forces 13 101 12 [1,4,0,0,6,8,9,7,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step224619 : Forces 13 101 12 [1,4,11,0,6,8,9,7,0,3,10,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step224620 : Forces 13 101 12 [1,4,0,11,6,8,9,7,0,3,10,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step224621 : Forces 13 101 12 [1,4,0,0,6,8,9,7,11,3,10,2] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step145841 : Forces 13 101 11 [1,4,0,0,6,8,9,7,0,3,10,2] [] Required := by
  refine splitGap ?_ step224618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224619⟩, step224620⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224621⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84696 : Forces 13 101 10 [1,4,0,0,6,8,9,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step145837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145838⟩, step145839⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145840⟩, True.intro⟩, step145841⟩, True.intro⟩
  decide +kernel

theorem step84697 : Forces 13 101 10 [1,4,0,0,6,8,0,7,9,3,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d4316918b41528e610728f34518828c2),(238,p 0xc98b50c5a488e730d1c318818c2),(358,p 0x64c5a888e730b1c318818c2),(357,p 0x19316a0e738b1c318818c2)] ?_
  decide +kernel

theorem step84698 : Forces 13 101 10 [1,4,0,0,6,8,0,7,0,3,9,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step40771 : Forces 13 101 9 [1,4,0,0,6,8,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step84693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84694⟩, step84695⟩, True.intro⟩, True.intro⟩, step84696⟩, True.intro⟩, step84697⟩, True.intro⟩, step84698⟩, True.intro⟩
  decide +kernel

theorem step84699 : Forces 13 101 10 [1,4,0,0,6,0,8,7,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step145842 : Forces 13 101 11 [1,4,9,0,6,0,8,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step145843 : Forces 13 101 11 [1,4,9,10,6,0,8,7,0,3,0,2] [] Required := by
  refine priced 10002 [(833,p 0x19316a2e5250292722418a),(834,p 0x19316a2a5250252722418a)] ?_
  decide +kernel

theorem step224622 : Forces 13 101 12 [1,4,9,0,6,10,8,7,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step224623 : Forces 13 101 12 [1,4,9,11,6,10,8,7,0,3,0,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step224624 : Forces 13 101 12 [1,4,9,0,6,10,8,7,11,3,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step224625 : Forces 13 101 12 [1,4,9,0,6,10,8,7,0,3,11,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step145844 : Forces 13 101 11 [1,4,9,0,6,10,8,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step224622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step224623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224624⟩, True.intro⟩, step224625⟩, True.intro⟩
  decide +kernel

theorem step145845 : Forces 13 101 11 [1,4,9,0,6,0,8,7,10,3,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step145846 : Forces 13 101 11 [1,4,9,0,6,0,8,7,0,3,10,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step84700 : Forces 13 101 10 [1,4,9,0,6,0,8,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step145842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145843⟩, True.intro⟩, step145844⟩, True.intro⟩, True.intro⟩, step145845⟩, True.intro⟩, step145846⟩, True.intro⟩
  decide +kernel

theorem step84701 : Forces 13 101 10 [1,4,0,9,6,0,8,7,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step84702 : Forces 13 101 10 [1,4,0,0,6,9,8,7,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step84703 : Forces 13 101 10 [1,4,0,0,6,0,8,7,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step145847 : Forces 13 101 11 [1,4,0,0,6,0,8,7,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step145848 : Forces 13 101 11 [1,4,10,0,6,0,8,7,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step387043 : Forces 13 101 14 [1,4,0,10,6,0,8,7,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step387044 : Forces 13 101 14 [1,4,13,10,6,0,8,7,0,3,9,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e4483143988),(2,p 0x318c)] ?_
  decide +kernel

theorem step450211 : Forces 13 101 18 [1,4,0,10,6,13,8,7,0,3,9,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450212 : Forces 13 101 18 [1,4,17,10,6,13,8,7,0,3,9,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step450213 : Forces 13 101 18 [1,4,0,10,6,13,8,7,17,3,9,2] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step448076 : Forces 13 101 17 [1,4,0,10,6,13,8,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step450211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450212⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450213⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440950 : Forces 13 101 16 [1,4,0,10,6,13,8,7,0,3,9,2] [] Required := by
  refine advance 3 5 ?_ step448076
  decide +kernel

theorem step423763 : Forces 13 101 15 [1,4,0,10,6,13,8,7,0,3,9,2] [] Required := by
  refine advance 6 8 ?_ step440950
  decide +kernel

theorem step387045 : Forces 13 101 14 [1,4,0,10,6,13,8,7,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423763
  decide +kernel

theorem step387046 : Forces 13 101 14 [1,4,0,10,6,0,8,7,13,3,9,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step318042 : Forces 13 101 13 [1,4,0,10,6,0,8,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step387043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387044⟩, True.intro⟩, True.intro⟩, step387045⟩, True.intro⟩, True.intro⟩, step387046⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224626 : Forces 13 101 12 [1,4,0,10,6,0,8,7,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318042
  decide +kernel

theorem step145849 : Forces 13 101 11 [1,4,0,10,6,0,8,7,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224626
  decide +kernel

theorem step387047 : Forces 13 101 14 [1,4,0,0,6,10,8,7,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step387048 : Forces 13 101 14 [1,4,13,0,6,10,8,7,0,3,9,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step450214 : Forces 13 101 18 [1,4,0,13,6,10,8,7,0,3,9,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step451004 : Forces 13 101 21 [1,4,17,13,6,10,8,7,0,3,9,2] [20] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step451005 : Forces 13 101 21 [1,4,17,13,6,10,8,7,20,3,9,2] [] Required := by
  refine collision 1 4 8 12 34 ?_
  decide +kernel

theorem step450966 : Forces 13 101 20 [1,4,17,13,6,10,8,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step451004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step451005⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step450783 : Forces 13 101 19 [1,4,17,13,6,10,8,7,0,3,9,2] [] Required := by
  refine advance 3 5 ?_ step450966
  decide +kernel

theorem step450215 : Forces 13 101 18 [1,4,17,13,6,10,8,7,0,3,9,2] [] Required := by
  refine advance 5 7 ?_ step450783
  decide +kernel

theorem step450216 : Forces 13 101 18 [1,4,0,13,6,10,8,7,17,3,9,2] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step448077 : Forces 13 101 17 [1,4,0,13,6,10,8,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step450214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450215⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450216⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440951 : Forces 13 101 16 [1,4,0,13,6,10,8,7,0,3,9,2] [] Required := by
  refine advance 4 6 ?_ step448077
  decide +kernel

theorem step423764 : Forces 13 101 15 [1,4,0,13,6,10,8,7,0,3,9,2] [] Required := by
  refine advance 6 8 ?_ step440951
  decide +kernel

theorem step387049 : Forces 13 101 14 [1,4,0,13,6,10,8,7,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423764
  decide +kernel

theorem step387050 : Forces 13 101 14 [1,4,0,0,6,10,8,7,13,3,9,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step318043 : Forces 13 101 13 [1,4,0,0,6,10,8,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step387047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387048⟩, step387049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387050⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224627 : Forces 13 101 12 [1,4,0,0,6,10,8,7,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318043
  decide +kernel

theorem step145850 : Forces 13 101 11 [1,4,0,0,6,10,8,7,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224627
  decide +kernel

theorem step145851 : Forces 13 101 11 [1,4,0,0,6,0,8,7,10,3,9,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step84704 : Forces 13 101 10 [1,4,0,0,6,0,8,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step145847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145848⟩, step145849⟩, True.intro⟩, step145850⟩, True.intro⟩, True.intro⟩, step145851⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40772 : Forces 13 101 9 [1,4,0,0,6,0,8,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step84699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84700⟩, step84701⟩, True.intro⟩, step84702⟩, True.intro⟩, True.intro⟩, step84703⟩, True.intro⟩, step84704⟩, True.intro⟩
  decide +kernel

theorem step40773 : Forces 13 101 9 [1,4,0,0,6,0,0,7,8,3,0,2] [] Required := by
  refine priced 10003 [(269,p 0x64c5a862d2316832a94629134618830c2),(215,p 0x64c5a862d231682a990628d34518828c2),(215,p 0x64c5a862d231682a88e628d2c518828c2),(215,p 0x3262d431692278c628d24318818c2),(215,p 0x3262d431692278c628b24318818c2),(323,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step84705 : Forces 13 101 10 [1,4,0,0,6,0,0,7,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step84706 : Forces 13 101 10 [1,4,9,0,6,0,0,7,0,3,8,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step318044 : Forces 13 101 13 [1,4,0,9,6,0,0,7,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step318045 : Forces 13 101 13 [1,4,12,9,6,0,0,7,0,3,8,2] [] Required := by
  refine priced 9 [(1,p 0xc9894134483143188),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step423765 : Forces 13 101 15 [1,4,0,9,6,12,0,7,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step423766 : Forces 13 101 15 [1,4,14,9,6,12,0,7,0,3,8,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step448078 : Forces 13 101 17 [1,4,0,9,6,12,14,7,0,3,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448079 : Forces 13 101 17 [1,4,16,9,6,12,14,7,0,3,8,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step448080 : Forces 13 101 17 [1,4,0,9,6,12,14,7,16,3,8,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step440952 : Forces 13 101 16 [1,4,0,9,6,12,14,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step448078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448080⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423767 : Forces 13 101 15 [1,4,0,9,6,12,14,7,0,3,8,2] [] Required := by
  refine advance 3 5 ?_ step440952
  decide +kernel

theorem step423768 : Forces 13 101 15 [1,4,0,9,6,12,0,7,14,3,8,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step387051 : Forces 13 101 14 [1,4,0,9,6,12,0,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step423765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423766⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423767⟩, True.intro⟩, step423768⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318046 : Forces 13 101 13 [1,4,0,9,6,12,0,7,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387051
  decide +kernel

theorem step423769 : Forces 13 101 15 [1,4,0,9,6,0,12,7,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step423770 : Forces 13 101 15 [1,4,14,9,6,0,12,7,0,3,8,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step448081 : Forces 13 101 17 [1,4,0,9,6,14,12,7,0,3,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448082 : Forces 13 101 17 [1,4,16,9,6,14,12,7,0,3,8,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step448083 : Forces 13 101 17 [1,4,0,9,6,14,12,7,16,3,8,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step440953 : Forces 13 101 16 [1,4,0,9,6,14,12,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step448081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423771 : Forces 13 101 15 [1,4,0,9,6,14,12,7,0,3,8,2] [] Required := by
  refine advance 3 5 ?_ step440953
  decide +kernel

theorem step423772 : Forces 13 101 15 [1,4,0,9,6,0,12,7,14,3,8,2] [] Required := by
  refine priced 9 [(1,p 0x44831431882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step387052 : Forces 13 101 14 [1,4,0,9,6,0,12,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step423769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423770⟩, True.intro⟩, True.intro⟩, step423771⟩, True.intro⟩, True.intro⟩, step423772⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318047 : Forces 13 101 13 [1,4,0,9,6,0,12,7,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387052
  decide +kernel

theorem step318048 : Forces 13 101 13 [1,4,0,9,6,0,0,7,12,3,8,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step224628 : Forces 13 101 12 [1,4,0,9,6,0,0,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step318044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318045⟩, True.intro⟩, True.intro⟩, step318046⟩, step318047⟩, True.intro⟩, step318048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145852 : Forces 13 101 11 [1,4,0,9,6,0,0,7,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step224628
  decide +kernel

theorem step84707 : Forces 13 101 10 [1,4,0,9,6,0,0,7,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step145852
  decide +kernel

theorem step318049 : Forces 13 101 13 [1,4,0,0,6,9,0,7,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step318050 : Forces 13 101 13 [1,4,12,0,6,9,0,7,0,3,8,2] [] Required := by
  refine priced 2 [(1,p 0x14948739c2108),(1,p 0x739c2108)] ?_
  decide +kernel

theorem step423773 : Forces 13 101 15 [1,4,0,12,6,9,0,7,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step423774 : Forces 13 101 15 [1,4,14,12,6,9,0,7,0,3,8,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step448084 : Forces 13 101 17 [1,4,0,12,6,9,14,7,0,3,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448085 : Forces 13 101 17 [1,4,16,12,6,9,14,7,0,3,8,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step448086 : Forces 13 101 17 [1,4,0,12,6,9,14,7,16,3,8,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step440954 : Forces 13 101 16 [1,4,0,12,6,9,14,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step448084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448086⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423775 : Forces 13 101 15 [1,4,0,12,6,9,14,7,0,3,8,2] [] Required := by
  refine advance 4 6 ?_ step440954
  decide +kernel

theorem step423776 : Forces 13 101 15 [1,4,0,12,6,9,0,7,14,3,8,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step387053 : Forces 13 101 14 [1,4,0,12,6,9,0,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step423773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423774⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423775⟩, True.intro⟩, step423776⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318051 : Forces 13 101 13 [1,4,0,12,6,9,0,7,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387053
  decide +kernel

theorem step423777 : Forces 13 101 15 [1,4,0,0,6,9,12,7,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step423778 : Forces 13 101 15 [1,4,14,0,6,9,12,7,0,3,8,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step448087 : Forces 13 101 17 [1,4,0,14,6,9,12,7,0,3,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448088 : Forces 13 101 17 [1,4,16,14,6,9,12,7,0,3,8,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step448089 : Forces 13 101 17 [1,4,0,14,6,9,12,7,16,3,8,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step440955 : Forces 13 101 16 [1,4,0,14,6,9,12,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step448087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423779 : Forces 13 101 15 [1,4,0,14,6,9,12,7,0,3,8,2] [] Required := by
  refine advance 4 6 ?_ step440955
  decide +kernel

theorem step423780 : Forces 13 101 15 [1,4,0,0,6,9,12,7,14,3,8,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step387054 : Forces 13 101 14 [1,4,0,0,6,9,12,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step423777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423778⟩, step423779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423780⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318052 : Forces 13 101 13 [1,4,0,0,6,9,12,7,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387054
  decide +kernel

theorem step318053 : Forces 13 101 13 [1,4,0,0,6,9,0,7,12,3,8,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step224629 : Forces 13 101 12 [1,4,0,0,6,9,0,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step318049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318050⟩, step318051⟩, True.intro⟩, True.intro⟩, step318052⟩, True.intro⟩, step318053⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145853 : Forces 13 101 11 [1,4,0,0,6,9,0,7,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step224629
  decide +kernel

theorem step84708 : Forces 13 101 10 [1,4,0,0,6,9,0,7,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step145853
  decide +kernel

theorem step318054 : Forces 13 101 13 [1,4,0,0,6,0,9,7,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step318055 : Forces 13 101 13 [1,4,12,0,6,0,9,7,0,3,8,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step423781 : Forces 13 101 15 [1,4,0,12,6,0,9,7,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step423782 : Forces 13 101 15 [1,4,14,12,6,0,9,7,0,3,8,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step440956 : Forces 13 101 16 [1,4,0,12,6,14,9,7,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440957 : Forces 13 101 16 [1,4,15,12,6,14,9,7,0,3,8,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step440958 : Forces 13 101 16 [1,4,0,12,6,14,9,7,15,3,8,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step423783 : Forces 13 101 15 [1,4,0,12,6,14,9,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step440956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423784 : Forces 13 101 15 [1,4,0,12,6,0,9,7,14,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step387055 : Forces 13 101 14 [1,4,0,12,6,0,9,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step423781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423782⟩, True.intro⟩, True.intro⟩, step423783⟩, True.intro⟩, True.intro⟩, step423784⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318056 : Forces 13 101 13 [1,4,0,12,6,0,9,7,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387055
  decide +kernel

theorem step423785 : Forces 13 101 15 [1,4,0,0,6,12,9,7,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step423786 : Forces 13 101 15 [1,4,14,0,6,12,9,7,0,3,8,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step440959 : Forces 13 101 16 [1,4,0,14,6,12,9,7,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440960 : Forces 13 101 16 [1,4,15,14,6,12,9,7,0,3,8,2] [] Required := by
  refine collision 0 4 4 8 34 ?_
  decide +kernel

theorem step440961 : Forces 13 101 16 [1,4,0,14,6,12,9,7,15,3,8,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step423787 : Forces 13 101 15 [1,4,0,14,6,12,9,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step440959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440960⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440961⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423788 : Forces 13 101 15 [1,4,0,0,6,12,9,7,14,3,8,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step387056 : Forces 13 101 14 [1,4,0,0,6,12,9,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step423785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423786⟩, step423787⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423788⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318057 : Forces 13 101 13 [1,4,0,0,6,12,9,7,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387056
  decide +kernel

theorem step318058 : Forces 13 101 13 [1,4,0,0,6,0,9,7,12,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step224630 : Forces 13 101 12 [1,4,0,0,6,0,9,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step318054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318055⟩, step318056⟩, True.intro⟩, step318057⟩, True.intro⟩, True.intro⟩, step318058⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145854 : Forces 13 101 11 [1,4,0,0,6,0,9,7,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step224630
  decide +kernel

theorem step84709 : Forces 13 101 10 [1,4,0,0,6,0,9,7,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step145854
  decide +kernel

theorem step84710 : Forces 13 101 10 [1,4,0,0,6,0,0,7,9,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step40774 : Forces 13 101 9 [1,4,0,0,6,0,0,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step84705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84706⟩, step84707⟩, True.intro⟩, step84708⟩, step84709⟩, True.intro⟩, step84710⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18383 : Forces 13 101 8 [1,4,0,0,6,0,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step40768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40769⟩, step40770⟩, True.intro⟩, step40771⟩, step40772⟩, True.intro⟩, step40773⟩, True.intro⟩, step40774⟩, True.intro⟩
  decide +kernel

theorem step40775 : Forces 13 101 9 [1,4,0,0,6,0,0,0,7,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca6990628f2c518828c2),(1,p 0xc98b50c5a49a688e628d24418820c2),(1,p 0x64c5a89a278c628b1c318818c2)] ?_
  decide +kernel

theorem step40776 : Forces 13 101 9 [1,4,8,0,6,0,0,0,7,3,0,2] [] Required := by
  refine priced 9998 [(238,p 0x64c5a862d265554931478c41862083102),(476,p 0x64c5a862d255544731468a41852082902),(873,p 0x19316a18b49544f1cc5162106),(80,p 0x89e318c),(238,p 0x1e318c)] ?_
  decide +kernel

theorem step40777 : Forces 13 101 9 [1,4,0,8,6,0,0,0,7,3,0,2] [] Required := by
  refine priced 20 [(1,p 0x64c5a862d265544731439882c518828c2),(1,p 0x64c5a862d255544731439882c418820c2),(1,p 0x64c5a862d25513c7314318824318818c2)] ?_
  decide +kernel

theorem step84711 : Forces 13 101 10 [1,4,0,0,6,8,0,0,7,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step84712 : Forces 13 101 10 [1,4,9,0,6,8,0,0,7,3,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step84713 : Forces 13 101 10 [1,4,0,9,6,8,0,0,7,3,0,2] [] Required := by
  refine priced 10000 [(488,p 0x3262d4316932a94730839439c834618830c2),(244,p 0x3262d431692a990730739439c82c418820c2),(609,p 0x19316a18b49544739839ca24318818c2),(244,p 0x64c5a889e39cc)] ?_
  decide +kernel

theorem step224631 : Forces 13 101 12 [1,4,0,0,6,8,9,0,7,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step318059 : Forces 13 101 13 [1,4,11,0,6,8,9,0,7,3,0,2] [12] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step318060 : Forces 13 101 13 [1,4,11,12,6,8,9,0,7,3,0,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step318061 : Forces 13 101 13 [1,4,11,0,6,8,9,12,7,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step318062 : Forces 13 101 13 [1,4,11,0,6,8,9,0,7,3,12,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step224632 : Forces 13 101 12 [1,4,11,0,6,8,9,0,7,3,0,2] [] Required := by
  refine splitGap ?_ step318059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318060⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318061⟩, True.intro⟩, True.intro⟩, step318062⟩, True.intro⟩
  decide +kernel

theorem step224633 : Forces 13 101 12 [1,4,0,11,6,8,9,0,7,3,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step224634 : Forces 13 101 12 [1,4,0,0,6,8,9,11,7,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step224635 : Forces 13 101 12 [1,4,0,0,6,8,9,0,7,3,11,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step145855 : Forces 13 101 11 [1,4,0,0,6,8,9,0,7,3,0,2] [] Required := by
  refine splitGap ?_ step224631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224632⟩, step224633⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224634⟩, True.intro⟩, True.intro⟩, step224635⟩, True.intro⟩
  decide +kernel

theorem step84714 : Forces 13 101 10 [1,4,0,0,6,8,9,0,7,3,0,2] [] Required := by
  refine advance 8 10 ?_ step145855
  decide +kernel

theorem step84715 : Forces 13 101 10 [1,4,0,0,6,8,0,9,7,3,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d4316918b41528e610728f34518828c2),(238,p 0xc98b50c5a488e730d1c318818c2),(358,p 0x64c5a888e730b1c318818c2),(357,p 0x19316a0e738b1c318818c2)] ?_
  decide +kernel

theorem step84716 : Forces 13 101 10 [1,4,0,0,6,8,0,0,7,3,9,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step40778 : Forces 13 101 9 [1,4,0,0,6,8,0,0,7,3,0,2] [] Required := by
  refine splitGap ?_ step84711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84712⟩, step84713⟩, True.intro⟩, True.intro⟩, step84714⟩, step84715⟩, True.intro⟩, True.intro⟩, step84716⟩, True.intro⟩
  decide +kernel

theorem step84717 : Forces 13 101 10 [1,4,0,0,6,0,8,0,7,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step84718 : Forces 13 101 10 [1,4,9,0,6,0,8,0,7,3,0,2] [] Required := by
  refine priced 10002 [(833,p 0x3262d431692a520e44731468a41842082102),(417,p 0x3262d431692a4a0e3c731468a41842082102),(417,p 0xc98b50c5a4a92838f1cc5162106),(1250,p 0x318c)] ?_
  decide +kernel

theorem step84719 : Forces 13 101 10 [1,4,0,9,6,0,8,0,7,3,0,2] [] Required := by
  refine priced 10002 [(196,p 0x3262d4316932520e44831439882c518828c2),(196,p 0x3262d431692e520e44731439882c518828c2),(588,p 0x3262d431692a520e44731439882c418820c2),(589,p 0x3262d431692a420e3c7314318824318818c2)] ?_
  decide +kernel

theorem step224636 : Forces 13 101 12 [1,4,0,0,6,9,8,0,7,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step224637 : Forces 13 101 12 [1,4,11,0,6,9,8,0,7,3,0,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step224638 : Forces 13 101 12 [1,4,0,11,6,9,8,0,7,3,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step224639 : Forces 13 101 12 [1,4,0,0,6,9,8,11,7,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step224640 : Forces 13 101 12 [1,4,0,0,6,9,8,0,7,3,11,2] [] Required := by
  refine collision 4 7 8 12 23 ?_
  decide +kernel

theorem step145856 : Forces 13 101 11 [1,4,0,0,6,9,8,0,7,3,0,2] [] Required := by
  refine splitGap ?_ step224636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224637⟩, step224638⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224639⟩, True.intro⟩, True.intro⟩, step224640⟩, True.intro⟩
  decide +kernel

theorem step84720 : Forces 13 101 10 [1,4,0,0,6,9,8,0,7,3,0,2] [] Required := by
  refine advance 8 10 ?_ step145856
  decide +kernel

theorem step84721 : Forces 13 101 10 [1,4,0,0,6,0,8,9,7,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step84722 : Forces 13 101 10 [1,4,0,0,6,0,8,0,7,3,9,2] [] Required := by
  refine priced 10001 [(351,p 0x64a41c88e628f2c518828c2),(175,p 0x54941c78e628d2c418820c2),(351,p 0x54941c78e628d24318818c2),(702,p 0x4c941c78e628d24318818c2),(351,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step40779 : Forces 13 101 9 [1,4,0,0,6,0,8,0,7,3,0,2] [] Required := by
  refine splitGap ?_ step84717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84718⟩, step84719⟩, True.intro⟩, step84720⟩, True.intro⟩, step84721⟩, True.intro⟩, True.intro⟩, step84722⟩, True.intro⟩
  decide +kernel

theorem step40780 : Forces 13 101 9 [1,4,0,0,6,0,0,8,7,3,0,2] [] Required := by
  refine priced 10003 [(269,p 0x64c5a862d2316832a94629134618830c2),(215,p 0x64c5a862d231682a990628d34518828c2),(215,p 0x64c5a862d231682a88e628d2c518828c2),(215,p 0x3262d431692278c628d24318818c2),(215,p 0x3262d431692278c628b24318818c2),(323,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step40781 : Forces 13 101 9 [1,4,0,0,6,0,0,0,7,3,8,2] [] Required := by
  refine collision 8 10 10 12 10 ?_
  decide +kernel

theorem step18384 : Forces 13 101 8 [1,4,0,0,6,0,0,0,7,3,0,2] [] Required := by
  refine splitGap ?_ step40775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40776⟩, step40777⟩, True.intro⟩, step40778⟩, step40779⟩, step40780⟩, True.intro⟩, True.intro⟩, step40781⟩, True.intro⟩
  decide +kernel

end Pure13L101
