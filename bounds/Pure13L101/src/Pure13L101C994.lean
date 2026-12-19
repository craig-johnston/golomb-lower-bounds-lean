import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step72523 : Forces 13 101 10 [1,3,0,0,6,0,0,8,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step131584 : Forces 13 101 11 [1,3,9,0,6,0,0,8,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step131585 : Forces 13 101 11 [1,3,9,10,6,0,0,8,0,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x32b9494134473143188)] ?_
  decide +kernel

theorem step131586 : Forces 13 101 11 [1,3,9,0,6,10,0,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step206748 : Forces 13 101 12 [1,3,9,0,6,0,10,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step206749 : Forces 13 101 12 [1,3,9,11,6,0,10,8,0,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x196494a04a4e4473143188)] ?_
  decide +kernel

theorem step416832 : Forces 13 101 15 [1,3,9,0,6,11,10,8,0,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step416833 : Forces 13 101 15 [1,3,9,14,6,11,10,8,0,0,5,2] [] Required := by
  refine collision 2 5 5 8 29 ?_
  decide +kernel

theorem step437625 : Forces 13 101 16 [1,3,9,0,6,11,10,8,14,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437626 : Forces 13 101 16 [1,3,9,15,6,11,10,8,14,0,5,2] [] Required := by
  refine collision 3 6 6 9 32 ?_
  decide +kernel

theorem step437627 : Forces 13 101 16 [1,3,9,0,6,11,10,8,14,15,5,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step416834 : Forces 13 101 15 [1,3,9,0,6,11,10,8,14,0,5,2] [] Required := by
  refine splitGap ?_ step437625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437626⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416835 : Forces 13 101 15 [1,3,9,0,6,11,10,8,0,14,5,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step374684 : Forces 13 101 14 [1,3,9,0,6,11,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step416832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416834⟩, step416835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298231 : Forces 13 101 13 [1,3,9,0,6,11,10,8,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step374684
  decide +kernel

theorem step206750 : Forces 13 101 12 [1,3,9,0,6,11,10,8,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step298231
  decide +kernel

theorem step416836 : Forces 13 101 15 [1,3,9,0,6,0,10,8,11,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step416837 : Forces 13 101 15 [1,3,9,14,6,0,10,8,11,0,5,2] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step437628 : Forces 13 101 16 [1,3,9,0,6,14,10,8,11,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437629 : Forces 13 101 16 [1,3,9,15,6,14,10,8,11,0,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step437630 : Forces 13 101 16 [1,3,9,0,6,14,10,8,11,15,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step416838 : Forces 13 101 15 [1,3,9,0,6,14,10,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step437628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416839 : Forces 13 101 15 [1,3,9,0,6,0,10,8,11,14,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step374685 : Forces 13 101 14 [1,3,9,0,6,0,10,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step416836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416837⟩, True.intro⟩, step416838⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298232 : Forces 13 101 13 [1,3,9,0,6,0,10,8,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step374685
  decide +kernel

theorem step206751 : Forces 13 101 12 [1,3,9,0,6,0,10,8,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step298232
  decide +kernel

theorem step206752 : Forces 13 101 12 [1,3,9,0,6,0,10,8,0,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step131587 : Forces 13 101 11 [1,3,9,0,6,0,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step206748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step206749⟩, True.intro⟩, step206750⟩, True.intro⟩, True.intro⟩, step206751⟩, step206752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206753 : Forces 13 101 12 [1,3,9,0,6,0,0,8,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step206754 : Forces 13 101 12 [1,3,9,11,6,0,0,8,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134473143188),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step416840 : Forces 13 101 15 [1,3,9,0,6,11,0,8,10,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step437631 : Forces 13 101 16 [1,3,9,14,6,11,0,8,10,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step437632 : Forces 13 101 16 [1,3,9,14,6,11,15,8,10,0,5,2] [] Required := by
  refine collision 0 5 6 9 33 ?_
  decide +kernel

theorem step437633 : Forces 13 101 16 [1,3,9,14,6,11,0,8,10,15,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step416841 : Forces 13 101 15 [1,3,9,14,6,11,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step437631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437632⟩, True.intro⟩, True.intro⟩, step437633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437634 : Forces 13 101 16 [1,3,9,0,6,11,14,8,10,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437635 : Forces 13 101 16 [1,3,9,15,6,11,14,8,10,0,5,2] [] Required := by
  refine collision 3 6 6 9 32 ?_
  decide +kernel

theorem step437636 : Forces 13 101 16 [1,3,9,0,6,11,14,8,10,15,5,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step416842 : Forces 13 101 15 [1,3,9,0,6,11,14,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step437634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437637 : Forces 13 101 16 [1,3,9,0,6,11,0,8,10,14,5,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step437638 : Forces 13 101 16 [1,3,9,15,6,11,0,8,10,14,5,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step437639 : Forces 13 101 16 [1,3,9,0,6,11,15,8,10,14,5,2] [] Required := by
  refine collision 4 7 7 10 32 ?_
  decide +kernel

theorem step416843 : Forces 13 101 15 [1,3,9,0,6,11,0,8,10,14,5,2] [] Required := by
  refine splitGap ?_ step437637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437638⟩, True.intro⟩, True.intro⟩, step437639⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374686 : Forces 13 101 14 [1,3,9,0,6,11,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step416840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416841⟩, True.intro⟩, True.intro⟩, step416842⟩, True.intro⟩, True.intro⟩, step416843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298233 : Forces 13 101 13 [1,3,9,0,6,11,0,8,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step374686
  decide +kernel

theorem step206755 : Forces 13 101 12 [1,3,9,0,6,11,0,8,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step298233
  decide +kernel

theorem step416844 : Forces 13 101 15 [1,3,9,0,6,0,11,8,10,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step416845 : Forces 13 101 15 [1,3,9,14,6,0,11,8,10,0,5,2] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step437640 : Forces 13 101 16 [1,3,9,0,6,14,11,8,10,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437641 : Forces 13 101 16 [1,3,9,15,6,14,11,8,10,0,5,2] [] Required := by
  refine collision 1 5 5 8 33 ?_
  decide +kernel

theorem step437642 : Forces 13 101 16 [1,3,9,0,6,14,11,8,10,15,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step416846 : Forces 13 101 15 [1,3,9,0,6,14,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step437640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416847 : Forces 13 101 15 [1,3,9,0,6,0,11,8,10,14,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step374687 : Forces 13 101 14 [1,3,9,0,6,0,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step416844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416845⟩, True.intro⟩, step416846⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298234 : Forces 13 101 13 [1,3,9,0,6,0,11,8,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step374687
  decide +kernel

theorem step206756 : Forces 13 101 12 [1,3,9,0,6,0,11,8,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step298234
  decide +kernel

theorem step206757 : Forces 13 101 12 [1,3,9,0,6,0,0,8,10,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step131588 : Forces 13 101 11 [1,3,9,0,6,0,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step206753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step206754⟩, True.intro⟩, step206755⟩, step206756⟩, True.intro⟩, True.intro⟩, step206757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131589 : Forces 13 101 11 [1,3,9,0,6,0,0,8,0,10,5,2] [] Required := by
  refine priced 1 [(1,p 0x4a523c63182108)] ?_
  decide +kernel

theorem step72524 : Forces 13 101 10 [1,3,9,0,6,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step131584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131585⟩, True.intro⟩, step131586⟩, step131587⟩, True.intro⟩, step131588⟩, step131589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131590 : Forces 13 101 11 [1,3,0,9,6,0,0,8,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step131591 : Forces 13 101 11 [1,3,10,9,6,0,0,8,0,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x32b9494134473143188)] ?_
  decide +kernel

theorem step206758 : Forces 13 101 12 [1,3,0,9,6,10,0,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step206759 : Forces 13 101 12 [1,3,11,9,6,10,0,8,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step298235 : Forces 13 101 13 [1,3,0,9,6,10,11,8,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step298236 : Forces 13 101 13 [1,3,12,9,6,10,11,8,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step374688 : Forces 13 101 14 [1,3,0,9,6,10,11,8,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374689 : Forces 13 101 14 [1,3,13,9,6,10,11,8,12,0,5,2] [] Required := by
  refine collision 1 5 6 9 31 ?_
  decide +kernel

theorem step374690 : Forces 13 101 14 [1,3,0,9,6,10,11,8,12,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step298237 : Forces 13 101 13 [1,3,0,9,6,10,11,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step374688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298238 : Forces 13 101 13 [1,3,0,9,6,10,11,8,0,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step206760 : Forces 13 101 12 [1,3,0,9,6,10,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step298235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298236⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298237⟩, step298238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298239 : Forces 13 101 13 [1,3,0,9,6,10,0,8,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step298240 : Forces 13 101 13 [1,3,12,9,6,10,0,8,11,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step374691 : Forces 13 101 14 [1,3,0,9,6,10,12,8,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374692 : Forces 13 101 14 [1,3,13,9,6,10,12,8,11,0,5,2] [] Required := by
  refine collision 1 5 6 9 31 ?_
  decide +kernel

theorem step374693 : Forces 13 101 14 [1,3,0,9,6,10,12,8,11,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step298241 : Forces 13 101 13 [1,3,0,9,6,10,12,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step374691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298242 : Forces 13 101 13 [1,3,0,9,6,10,0,8,11,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step206761 : Forces 13 101 12 [1,3,0,9,6,10,0,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step298239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298240⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298241⟩, True.intro⟩, True.intro⟩, step298242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206762 : Forces 13 101 12 [1,3,0,9,6,10,0,8,0,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step131592 : Forces 13 101 11 [1,3,0,9,6,10,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step206758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206759⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206760⟩, True.intro⟩, step206761⟩, step206762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206763 : Forces 13 101 12 [1,3,0,9,6,0,10,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step206764 : Forces 13 101 12 [1,3,11,9,6,0,10,8,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step298243 : Forces 13 101 13 [1,3,0,9,6,11,10,8,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step298244 : Forces 13 101 13 [1,3,12,9,6,11,10,8,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step374694 : Forces 13 101 14 [1,3,0,9,6,11,10,8,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374695 : Forces 13 101 14 [1,3,13,9,6,11,10,8,12,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step374696 : Forces 13 101 14 [1,3,0,9,6,11,10,8,12,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step298245 : Forces 13 101 13 [1,3,0,9,6,11,10,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step374694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374695⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298246 : Forces 13 101 13 [1,3,0,9,6,11,10,8,0,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step206765 : Forces 13 101 12 [1,3,0,9,6,11,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step298243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298244⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298245⟩, step298246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298247 : Forces 13 101 13 [1,3,0,9,6,0,10,8,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step298248 : Forces 13 101 13 [1,3,12,9,6,0,10,8,11,0,5,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step298249 : Forces 13 101 13 [1,3,0,9,6,12,10,8,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step298250 : Forces 13 101 13 [1,3,0,9,6,0,10,8,11,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step206766 : Forces 13 101 12 [1,3,0,9,6,0,10,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step298247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298248⟩, True.intro⟩, True.intro⟩, step298249⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206767 : Forces 13 101 12 [1,3,0,9,6,0,10,8,0,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step131593 : Forces 13 101 11 [1,3,0,9,6,0,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step206763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206764⟩, True.intro⟩, True.intro⟩, step206765⟩, True.intro⟩, True.intro⟩, step206766⟩, step206767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206768 : Forces 13 101 12 [1,3,0,9,6,0,0,8,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step206769 : Forces 13 101 12 [1,3,11,9,6,0,0,8,10,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step298251 : Forces 13 101 13 [1,3,0,9,6,11,0,8,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step298252 : Forces 13 101 13 [1,3,12,9,6,11,0,8,10,0,5,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step374697 : Forces 13 101 14 [1,3,0,9,6,11,12,8,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374698 : Forces 13 101 14 [1,3,13,9,6,11,12,8,10,0,5,2] [] Required := by
  refine collision 1 5 5 8 31 ?_
  decide +kernel

theorem step374699 : Forces 13 101 14 [1,3,0,9,6,11,12,8,10,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step298253 : Forces 13 101 13 [1,3,0,9,6,11,12,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step374697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298254 : Forces 13 101 13 [1,3,0,9,6,11,0,8,10,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step206770 : Forces 13 101 12 [1,3,0,9,6,11,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step298251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298252⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298253⟩, True.intro⟩, True.intro⟩, step298254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298255 : Forces 13 101 13 [1,3,0,9,6,0,11,8,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step298256 : Forces 13 101 13 [1,3,12,9,6,0,11,8,10,0,5,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step298257 : Forces 13 101 13 [1,3,0,9,6,12,11,8,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step298258 : Forces 13 101 13 [1,3,0,9,6,0,11,8,10,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step206771 : Forces 13 101 12 [1,3,0,9,6,0,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step298255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298256⟩, True.intro⟩, True.intro⟩, step298257⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206772 : Forces 13 101 12 [1,3,0,9,6,0,0,8,10,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step131594 : Forces 13 101 11 [1,3,0,9,6,0,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step206768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206769⟩, True.intro⟩, True.intro⟩, step206770⟩, step206771⟩, True.intro⟩, True.intro⟩, step206772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131595 : Forces 13 101 11 [1,3,0,9,6,0,0,8,0,10,5,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step72525 : Forces 13 101 10 [1,3,0,9,6,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step131590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131591⟩, True.intro⟩, True.intro⟩, step131592⟩, step131593⟩, True.intro⟩, step131594⟩, step131595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131596 : Forces 13 101 11 [1,3,0,0,6,9,0,8,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step206773 : Forces 13 101 12 [1,3,10,0,6,9,0,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step206774 : Forces 13 101 12 [1,3,10,11,6,9,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1964c4a0992730839439c8),(834,p 0x65325282239cc)] ?_
  decide +kernel

theorem step298259 : Forces 13 101 13 [1,3,10,0,6,9,11,8,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step298260 : Forces 13 101 13 [1,3,10,12,6,9,11,8,0,0,5,2] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step298261 : Forces 13 101 13 [1,3,10,0,6,9,11,8,12,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step298262 : Forces 13 101 13 [1,3,10,0,6,9,11,8,0,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step206775 : Forces 13 101 12 [1,3,10,0,6,9,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step298259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step298260⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298261⟩, step298262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298263 : Forces 13 101 13 [1,3,10,0,6,9,0,8,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step446212 : Forces 13 101 17 [1,3,10,12,6,9,0,8,11,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step446213 : Forces 13 101 17 [1,3,10,12,6,9,16,8,11,0,5,2] [] Required := by
  refine collision 1 4 5 7 25 ?_
  decide +kernel

theorem step446214 : Forces 13 101 17 [1,3,10,12,6,9,0,8,11,16,5,2] [] Required := by
  refine collision 0 5 8 11 32 ?_
  decide +kernel

theorem step437643 : Forces 13 101 16 [1,3,10,12,6,9,0,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step446212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446213⟩, True.intro⟩, True.intro⟩, step446214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416848 : Forces 13 101 15 [1,3,10,12,6,9,0,8,11,0,5,2] [] Required := by
  refine advance 4 6 ?_ step437643
  decide +kernel

theorem step374700 : Forces 13 101 14 [1,3,10,12,6,9,0,8,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step416848
  decide +kernel

theorem step298264 : Forces 13 101 13 [1,3,10,12,6,9,0,8,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step374700
  decide +kernel

theorem step446215 : Forces 13 101 17 [1,3,10,0,6,9,12,8,11,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446216 : Forces 13 101 17 [1,3,10,16,6,9,12,8,11,0,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step446217 : Forces 13 101 17 [1,3,10,0,6,9,12,8,11,16,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step437644 : Forces 13 101 16 [1,3,10,0,6,9,12,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step446215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416849 : Forces 13 101 15 [1,3,10,0,6,9,12,8,11,0,5,2] [] Required := by
  refine advance 4 6 ?_ step437644
  decide +kernel

theorem step374701 : Forces 13 101 14 [1,3,10,0,6,9,12,8,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step416849
  decide +kernel

theorem step298265 : Forces 13 101 13 [1,3,10,0,6,9,12,8,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step374701
  decide +kernel

theorem step298266 : Forces 13 101 13 [1,3,10,0,6,9,0,8,11,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step206776 : Forces 13 101 12 [1,3,10,0,6,9,0,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step298263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step298264⟩, True.intro⟩, True.intro⟩, step298265⟩, True.intro⟩, True.intro⟩, step298266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206777 : Forces 13 101 12 [1,3,10,0,6,9,0,8,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step131597 : Forces 13 101 11 [1,3,10,0,6,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step206773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step206774⟩, True.intro⟩, True.intro⟩, step206775⟩, True.intro⟩, step206776⟩, step206777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206778 : Forces 13 101 12 [1,3,0,10,6,9,0,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step206779 : Forces 13 101 12 [1,3,11,10,6,9,0,8,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step298267 : Forces 13 101 13 [1,3,0,10,6,9,11,8,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step298268 : Forces 13 101 13 [1,3,12,10,6,9,11,8,0,0,5,2] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step298269 : Forces 13 101 13 [1,3,0,10,6,9,11,8,12,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step298270 : Forces 13 101 13 [1,3,0,10,6,9,11,8,0,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step206780 : Forces 13 101 12 [1,3,0,10,6,9,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step298267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298269⟩, step298270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298271 : Forces 13 101 13 [1,3,0,10,6,9,0,8,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step298272 : Forces 13 101 13 [1,3,12,10,6,9,0,8,11,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step374702 : Forces 13 101 14 [1,3,0,10,6,9,12,8,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374703 : Forces 13 101 14 [1,3,13,10,6,9,12,8,11,0,5,2] [] Required := by
  refine collision 2 5 5 8 29 ?_
  decide +kernel

theorem step374704 : Forces 13 101 14 [1,3,0,10,6,9,12,8,11,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step298273 : Forces 13 101 13 [1,3,0,10,6,9,12,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step374702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298274 : Forces 13 101 13 [1,3,0,10,6,9,0,8,11,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step206781 : Forces 13 101 12 [1,3,0,10,6,9,0,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step298271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298272⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298273⟩, True.intro⟩, True.intro⟩, step298274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206782 : Forces 13 101 12 [1,3,0,10,6,9,0,8,0,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step131598 : Forces 13 101 11 [1,3,0,10,6,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step206778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206779⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206780⟩, True.intro⟩, step206781⟩, step206782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206783 : Forces 13 101 12 [1,3,0,0,6,9,10,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step206784 : Forces 13 101 12 [1,3,11,0,6,9,10,8,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step298275 : Forces 13 101 13 [1,3,0,11,6,9,10,8,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step298276 : Forces 13 101 13 [1,3,12,11,6,9,10,8,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step374705 : Forces 13 101 14 [1,3,0,11,6,9,10,8,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374706 : Forces 13 101 14 [1,3,13,11,6,9,10,8,12,0,5,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step374707 : Forces 13 101 14 [1,3,0,11,6,9,10,8,12,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step298277 : Forces 13 101 13 [1,3,0,11,6,9,10,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step374705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374706⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298278 : Forces 13 101 13 [1,3,0,11,6,9,10,8,0,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step206785 : Forces 13 101 12 [1,3,0,11,6,9,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step298275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298277⟩, step298278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206786 : Forces 13 101 12 [1,3,0,0,6,9,10,8,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step206787 : Forces 13 101 12 [1,3,0,0,6,9,10,8,0,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step131599 : Forces 13 101 11 [1,3,0,0,6,9,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step206783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206784⟩, step206785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206786⟩, step206787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206788 : Forces 13 101 12 [1,3,0,0,6,9,0,8,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step206789 : Forces 13 101 12 [1,3,11,0,6,9,0,8,10,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step298279 : Forces 13 101 13 [1,3,0,11,6,9,0,8,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step298280 : Forces 13 101 13 [1,3,12,11,6,9,0,8,10,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step374708 : Forces 13 101 14 [1,3,0,11,6,9,12,8,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374709 : Forces 13 101 14 [1,3,13,11,6,9,12,8,10,0,5,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step374710 : Forces 13 101 14 [1,3,0,11,6,9,12,8,10,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step298281 : Forces 13 101 13 [1,3,0,11,6,9,12,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step374708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298282 : Forces 13 101 13 [1,3,0,11,6,9,0,8,10,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step206790 : Forces 13 101 12 [1,3,0,11,6,9,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step298279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298280⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298281⟩, True.intro⟩, True.intro⟩, step298282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298283 : Forces 13 101 13 [1,3,0,0,6,9,11,8,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step298284 : Forces 13 101 13 [1,3,12,0,6,9,11,8,10,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step298285 : Forces 13 101 13 [1,3,0,12,6,9,11,8,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step298286 : Forces 13 101 13 [1,3,0,0,6,9,11,8,10,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step206791 : Forces 13 101 12 [1,3,0,0,6,9,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step298283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298284⟩, step298285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206792 : Forces 13 101 12 [1,3,0,0,6,9,0,8,10,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step131600 : Forces 13 101 11 [1,3,0,0,6,9,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step206788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206789⟩, step206790⟩, True.intro⟩, True.intro⟩, step206791⟩, True.intro⟩, True.intro⟩, step206792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131601 : Forces 13 101 11 [1,3,0,0,6,9,0,8,0,10,5,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step72526 : Forces 13 101 10 [1,3,0,0,6,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step131596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131597⟩, step131598⟩, True.intro⟩, True.intro⟩, step131599⟩, True.intro⟩, step131600⟩, step131601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131602 : Forces 13 101 11 [1,3,0,0,6,0,9,8,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step206793 : Forces 13 101 12 [1,3,10,0,6,0,9,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step206794 : Forces 13 101 12 [1,3,10,11,6,0,9,8,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step206795 : Forces 13 101 12 [1,3,10,0,6,11,9,8,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step298287 : Forces 13 101 13 [1,3,10,0,6,0,9,8,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step298288 : Forces 13 101 13 [1,3,10,12,6,0,9,8,11,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step437645 : Forces 13 101 16 [1,3,10,0,6,12,9,8,11,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437646 : Forces 13 101 16 [1,3,10,15,6,12,9,8,11,0,5,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step446218 : Forces 13 101 17 [1,3,10,0,6,12,9,8,11,15,5,2] [16] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step446219 : Forces 13 101 17 [1,3,10,16,6,12,9,8,11,15,5,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step437647 : Forces 13 101 16 [1,3,10,0,6,12,9,8,11,15,5,2] [] Required := by
  refine splitGap ?_ step446218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446219⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416850 : Forces 13 101 15 [1,3,10,0,6,12,9,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step437645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374711 : Forces 13 101 14 [1,3,10,0,6,12,9,8,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step416850
  decide +kernel

theorem step298289 : Forces 13 101 13 [1,3,10,0,6,12,9,8,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step374711
  decide +kernel

theorem step298290 : Forces 13 101 13 [1,3,10,0,6,0,9,8,11,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step206796 : Forces 13 101 12 [1,3,10,0,6,0,9,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step298287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step298288⟩, True.intro⟩, step298289⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206797 : Forces 13 101 12 [1,3,10,0,6,0,9,8,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step131603 : Forces 13 101 11 [1,3,10,0,6,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step206793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step206794⟩, True.intro⟩, step206795⟩, True.intro⟩, True.intro⟩, step206796⟩, step206797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206798 : Forces 13 101 12 [1,3,0,10,6,0,9,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step298291 : Forces 13 101 13 [1,3,11,10,6,0,9,8,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step298292 : Forces 13 101 13 [1,3,11,10,6,12,9,8,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step374712 : Forces 13 101 14 [1,3,11,10,6,0,9,8,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step374713 : Forces 13 101 14 [1,3,11,10,6,13,9,8,12,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step374714 : Forces 13 101 14 [1,3,11,10,6,0,9,8,12,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step298293 : Forces 13 101 13 [1,3,11,10,6,0,9,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step374712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374713⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298294 : Forces 13 101 13 [1,3,11,10,6,0,9,8,0,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step206799 : Forces 13 101 12 [1,3,11,10,6,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step298291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298292⟩, True.intro⟩, True.intro⟩, step298293⟩, step298294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206800 : Forces 13 101 12 [1,3,0,10,6,11,9,8,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step298295 : Forces 13 101 13 [1,3,0,10,6,0,9,8,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step298296 : Forces 13 101 13 [1,3,12,10,6,0,9,8,11,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step298297 : Forces 13 101 13 [1,3,0,10,6,12,9,8,11,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step298298 : Forces 13 101 13 [1,3,0,10,6,0,9,8,11,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step206801 : Forces 13 101 12 [1,3,0,10,6,0,9,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step298295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298296⟩, True.intro⟩, True.intro⟩, step298297⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206802 : Forces 13 101 12 [1,3,0,10,6,0,9,8,0,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step131604 : Forces 13 101 11 [1,3,0,10,6,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step206798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206799⟩, True.intro⟩, True.intro⟩, step206800⟩, True.intro⟩, True.intro⟩, step206801⟩, step206802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206803 : Forces 13 101 12 [1,3,0,0,6,10,9,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step298299 : Forces 13 101 13 [1,3,11,0,6,10,9,8,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step298300 : Forces 13 101 13 [1,3,11,12,6,10,9,8,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step374715 : Forces 13 101 14 [1,3,11,0,6,10,9,8,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step374716 : Forces 13 101 14 [1,3,11,13,6,10,9,8,12,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step374717 : Forces 13 101 14 [1,3,11,0,6,10,9,8,12,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step298301 : Forces 13 101 13 [1,3,11,0,6,10,9,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step374715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step374716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298302 : Forces 13 101 13 [1,3,11,0,6,10,9,8,0,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step206804 : Forces 13 101 12 [1,3,11,0,6,10,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step298299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step298300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298301⟩, step298302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206805 : Forces 13 101 12 [1,3,0,11,6,10,9,8,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step206806 : Forces 13 101 12 [1,3,0,0,6,10,9,8,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step206807 : Forces 13 101 12 [1,3,0,0,6,10,9,8,0,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step131605 : Forces 13 101 11 [1,3,0,0,6,10,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step206803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206804⟩, step206805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206806⟩, step206807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206808 : Forces 13 101 12 [1,3,0,0,6,0,9,8,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step298303 : Forces 13 101 13 [1,3,11,0,6,0,9,8,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step298304 : Forces 13 101 13 [1,3,11,12,6,0,9,8,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step298305 : Forces 13 101 13 [1,3,11,0,6,12,9,8,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step298306 : Forces 13 101 13 [1,3,11,0,6,0,9,8,10,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step206809 : Forces 13 101 12 [1,3,11,0,6,0,9,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step298303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step298304⟩, True.intro⟩, step298305⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206810 : Forces 13 101 12 [1,3,0,11,6,0,9,8,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step206811 : Forces 13 101 12 [1,3,0,0,6,11,9,8,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step206812 : Forces 13 101 12 [1,3,0,0,6,0,9,8,10,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step131606 : Forces 13 101 11 [1,3,0,0,6,0,9,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step206808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206809⟩, step206810⟩, True.intro⟩, step206811⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131607 : Forces 13 101 11 [1,3,0,0,6,0,9,8,0,10,5,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step72527 : Forces 13 101 10 [1,3,0,0,6,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step131602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131603⟩, step131604⟩, True.intro⟩, step131605⟩, True.intro⟩, True.intro⟩, step131606⟩, step131607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131608 : Forces 13 101 11 [1,3,0,0,6,0,0,8,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step206813 : Forces 13 101 12 [1,3,10,0,6,0,0,8,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step206814 : Forces 13 101 12 [1,3,10,11,6,0,0,8,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step206815 : Forces 13 101 12 [1,3,10,0,6,11,0,8,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step298307 : Forces 13 101 13 [1,3,10,0,6,0,11,8,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step298308 : Forces 13 101 13 [1,3,10,12,6,0,11,8,9,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step437648 : Forces 13 101 16 [1,3,10,0,6,12,11,8,9,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437649 : Forces 13 101 16 [1,3,10,15,6,12,11,8,9,0,5,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step437650 : Forces 13 101 16 [1,3,10,0,6,12,11,8,9,15,5,2] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step416851 : Forces 13 101 15 [1,3,10,0,6,12,11,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step437648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374718 : Forces 13 101 14 [1,3,10,0,6,12,11,8,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step416851
  decide +kernel

theorem step298309 : Forces 13 101 13 [1,3,10,0,6,12,11,8,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step374718
  decide +kernel

theorem step298310 : Forces 13 101 13 [1,3,10,0,6,0,11,8,9,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step206816 : Forces 13 101 12 [1,3,10,0,6,0,11,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step298307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step298308⟩, True.intro⟩, step298309⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206817 : Forces 13 101 12 [1,3,10,0,6,0,0,8,9,11,5,2] [] Required := by
  refine priced 9998 [(833,p 0x1344731468a41852082902),(2500,p 0x113463142108)] ?_
  decide +kernel

theorem step131609 : Forces 13 101 11 [1,3,10,0,6,0,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step206813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step206814⟩, True.intro⟩, step206815⟩, step206816⟩, True.intro⟩, True.intro⟩, step206817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206818 : Forces 13 101 12 [1,3,0,10,6,0,0,8,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step298311 : Forces 13 101 13 [1,3,11,10,6,0,0,8,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step374719 : Forces 13 101 14 [1,3,11,10,6,12,0,8,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step374720 : Forces 13 101 14 [1,3,11,10,6,12,13,8,9,0,5,2] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step374721 : Forces 13 101 14 [1,3,11,10,6,12,0,8,9,13,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step298312 : Forces 13 101 13 [1,3,11,10,6,12,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step374719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374720⟩, True.intro⟩, True.intro⟩, step374721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374722 : Forces 13 101 14 [1,3,11,10,6,0,12,8,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step374723 : Forces 13 101 14 [1,3,11,10,6,13,12,8,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step374724 : Forces 13 101 14 [1,3,11,10,6,0,12,8,9,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step298313 : Forces 13 101 13 [1,3,11,10,6,0,12,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step374722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374723⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298314 : Forces 13 101 13 [1,3,11,10,6,0,0,8,9,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step206819 : Forces 13 101 12 [1,3,11,10,6,0,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step298311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298312⟩, step298313⟩, True.intro⟩, True.intro⟩, step298314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206820 : Forces 13 101 12 [1,3,0,10,6,11,0,8,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step298315 : Forces 13 101 13 [1,3,0,10,6,0,11,8,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step298316 : Forces 13 101 13 [1,3,12,10,6,0,11,8,9,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step298317 : Forces 13 101 13 [1,3,0,10,6,12,11,8,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step298318 : Forces 13 101 13 [1,3,0,10,6,0,11,8,9,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step206821 : Forces 13 101 12 [1,3,0,10,6,0,11,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step298315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298316⟩, True.intro⟩, True.intro⟩, step298317⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206822 : Forces 13 101 12 [1,3,0,10,6,0,0,8,9,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step131610 : Forces 13 101 11 [1,3,0,10,6,0,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step206818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206819⟩, True.intro⟩, True.intro⟩, step206820⟩, step206821⟩, True.intro⟩, True.intro⟩, step206822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206823 : Forces 13 101 12 [1,3,0,0,6,10,0,8,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step298319 : Forces 13 101 13 [1,3,11,0,6,10,0,8,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step374725 : Forces 13 101 14 [1,3,11,12,6,10,0,8,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step374726 : Forces 13 101 14 [1,3,11,12,6,10,13,8,9,0,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step374727 : Forces 13 101 14 [1,3,11,12,6,10,0,8,9,13,5,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step298320 : Forces 13 101 13 [1,3,11,12,6,10,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step374725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374726⟩, True.intro⟩, True.intro⟩, step374727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374728 : Forces 13 101 14 [1,3,11,0,6,10,12,8,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step374729 : Forces 13 101 14 [1,3,11,13,6,10,12,8,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step374730 : Forces 13 101 14 [1,3,11,0,6,10,12,8,9,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step298321 : Forces 13 101 13 [1,3,11,0,6,10,12,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step374728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step374729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298322 : Forces 13 101 13 [1,3,11,0,6,10,0,8,9,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step206824 : Forces 13 101 12 [1,3,11,0,6,10,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step298319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step298320⟩, True.intro⟩, True.intro⟩, step298321⟩, True.intro⟩, True.intro⟩, step298322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206825 : Forces 13 101 12 [1,3,0,11,6,10,0,8,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step298323 : Forces 13 101 13 [1,3,0,0,6,10,11,8,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step298324 : Forces 13 101 13 [1,3,12,0,6,10,11,8,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step298325 : Forces 13 101 13 [1,3,0,12,6,10,11,8,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step298326 : Forces 13 101 13 [1,3,0,0,6,10,11,8,9,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step206826 : Forces 13 101 12 [1,3,0,0,6,10,11,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step298323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298324⟩, step298325⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206827 : Forces 13 101 12 [1,3,0,0,6,10,0,8,9,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step131611 : Forces 13 101 11 [1,3,0,0,6,10,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step206823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206824⟩, step206825⟩, True.intro⟩, True.intro⟩, step206826⟩, True.intro⟩, True.intro⟩, step206827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206828 : Forces 13 101 12 [1,3,0,0,6,0,10,8,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step298327 : Forces 13 101 13 [1,3,11,0,6,0,10,8,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step298328 : Forces 13 101 13 [1,3,11,12,6,0,10,8,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step298329 : Forces 13 101 13 [1,3,11,0,6,12,10,8,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step298330 : Forces 13 101 13 [1,3,11,0,6,0,10,8,9,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step206829 : Forces 13 101 12 [1,3,11,0,6,0,10,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step298327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step298328⟩, True.intro⟩, step298329⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206830 : Forces 13 101 12 [1,3,0,11,6,0,10,8,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step206831 : Forces 13 101 12 [1,3,0,0,6,11,10,8,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step206832 : Forces 13 101 12 [1,3,0,0,6,0,10,8,9,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step131612 : Forces 13 101 11 [1,3,0,0,6,0,10,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step206828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206829⟩, step206830⟩, True.intro⟩, step206831⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131613 : Forces 13 101 11 [1,3,0,0,6,0,0,8,9,10,5,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step72528 : Forces 13 101 10 [1,3,0,0,6,0,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step131608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131609⟩, step131610⟩, True.intro⟩, step131611⟩, step131612⟩, True.intro⟩, True.intro⟩, step131613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131614 : Forces 13 101 11 [1,3,0,0,6,0,0,8,0,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step131615 : Forces 13 101 11 [1,3,10,0,6,0,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step131616 : Forces 13 101 11 [1,3,0,10,6,0,0,8,0,9,5,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step131617 : Forces 13 101 11 [1,3,0,0,6,10,0,8,0,9,5,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step206833 : Forces 13 101 12 [1,3,0,0,6,0,10,8,0,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step206834 : Forces 13 101 12 [1,3,11,0,6,0,10,8,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step298331 : Forces 13 101 13 [1,3,0,11,6,0,10,8,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step298332 : Forces 13 101 13 [1,3,12,11,6,0,10,8,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step298333 : Forces 13 101 13 [1,3,0,11,6,12,10,8,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step374731 : Forces 13 101 14 [1,3,0,11,6,0,10,8,12,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step374732 : Forces 13 101 14 [1,3,13,11,6,0,10,8,12,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step374733 : Forces 13 101 14 [1,3,0,11,6,13,10,8,12,9,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step298334 : Forces 13 101 13 [1,3,0,11,6,0,10,8,12,9,5,2] [] Required := by
  refine splitGap ?_ step374731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374732⟩, True.intro⟩, True.intro⟩, step374733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206835 : Forces 13 101 12 [1,3,0,11,6,0,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step298331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298332⟩, True.intro⟩, True.intro⟩, step298333⟩, True.intro⟩, True.intro⟩, step298334⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298335 : Forces 13 101 13 [1,3,0,0,6,11,10,8,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step298336 : Forces 13 101 13 [1,3,12,0,6,11,10,8,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step298337 : Forces 13 101 13 [1,3,0,12,6,11,10,8,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step298338 : Forces 13 101 13 [1,3,0,0,6,11,10,8,12,9,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step206836 : Forces 13 101 12 [1,3,0,0,6,11,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step298335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298336⟩, step298337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298338⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298339 : Forces 13 101 13 [1,3,0,0,6,0,10,8,11,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step298340 : Forces 13 101 13 [1,3,12,0,6,0,10,8,11,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step298341 : Forces 13 101 13 [1,3,0,12,6,0,10,8,11,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step298342 : Forces 13 101 13 [1,3,0,0,6,12,10,8,11,9,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step206837 : Forces 13 101 12 [1,3,0,0,6,0,10,8,11,9,5,2] [] Required := by
  refine splitGap ?_ step298339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298340⟩, step298341⟩, True.intro⟩, step298342⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131618 : Forces 13 101 11 [1,3,0,0,6,0,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step206833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206834⟩, step206835⟩, True.intro⟩, step206836⟩, True.intro⟩, True.intro⟩, step206837⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206838 : Forces 13 101 12 [1,3,0,0,6,0,0,8,10,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step206839 : Forces 13 101 12 [1,3,11,0,6,0,0,8,10,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step298343 : Forces 13 101 13 [1,3,0,11,6,0,0,8,10,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step298344 : Forces 13 101 13 [1,3,12,11,6,0,0,8,10,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step298345 : Forces 13 101 13 [1,3,0,11,6,12,0,8,10,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step374734 : Forces 13 101 14 [1,3,0,11,6,0,12,8,10,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step374735 : Forces 13 101 14 [1,3,13,11,6,0,12,8,10,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step374736 : Forces 13 101 14 [1,3,0,11,6,13,12,8,10,9,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step298346 : Forces 13 101 13 [1,3,0,11,6,0,12,8,10,9,5,2] [] Required := by
  refine splitGap ?_ step374734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374735⟩, True.intro⟩, True.intro⟩, step374736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206840 : Forces 13 101 12 [1,3,0,11,6,0,0,8,10,9,5,2] [] Required := by
  refine splitGap ?_ step298343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298344⟩, True.intro⟩, True.intro⟩, step298345⟩, step298346⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298347 : Forces 13 101 13 [1,3,0,0,6,11,0,8,10,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step298348 : Forces 13 101 13 [1,3,12,0,6,11,0,8,10,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step298349 : Forces 13 101 13 [1,3,0,12,6,11,0,8,10,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step374737 : Forces 13 101 14 [1,3,0,0,6,11,12,8,10,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step374738 : Forces 13 101 14 [1,3,13,0,6,11,12,8,10,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step374739 : Forces 13 101 14 [1,3,0,13,6,11,12,8,10,9,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step298350 : Forces 13 101 13 [1,3,0,0,6,11,12,8,10,9,5,2] [] Required := by
  refine splitGap ?_ step374737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374738⟩, step374739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206841 : Forces 13 101 12 [1,3,0,0,6,11,0,8,10,9,5,2] [] Required := by
  refine splitGap ?_ step298347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298348⟩, step298349⟩, True.intro⟩, True.intro⟩, step298350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206842 : Forces 13 101 12 [1,3,0,0,6,0,11,8,10,9,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step131619 : Forces 13 101 11 [1,3,0,0,6,0,0,8,10,9,5,2] [] Required := by
  refine splitGap ?_ step206838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206839⟩, step206840⟩, True.intro⟩, step206841⟩, step206842⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72529 : Forces 13 101 10 [1,3,0,0,6,0,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step131614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131615⟩, step131616⟩, True.intro⟩, step131617⟩, step131618⟩, True.intro⟩, step131619⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33645 : Forces 13 101 9 [1,3,0,0,6,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step72523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72524⟩, step72525⟩, True.intro⟩, step72526⟩, step72527⟩, True.intro⟩, step72528⟩, step72529⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
