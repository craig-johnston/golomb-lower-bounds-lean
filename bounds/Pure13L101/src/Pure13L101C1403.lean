import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step82949 : Forces 13 101 10 [1,7,0,0,5,0,0,3,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step143721 : Forces 13 101 11 [1,7,9,0,5,0,0,3,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step221626 : Forces 13 101 12 [1,7,9,10,5,0,0,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step221627 : Forces 13 101 12 [1,7,9,10,5,11,0,3,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step314810 : Forces 13 101 13 [1,7,9,10,5,0,11,3,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step314811 : Forces 13 101 13 [1,7,9,10,5,12,11,3,0,0,4,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step314812 : Forces 13 101 13 [1,7,9,10,5,0,11,3,12,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step314813 : Forces 13 101 13 [1,7,9,10,5,0,11,3,0,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step221628 : Forces 13 101 12 [1,7,9,10,5,0,11,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step314810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314811⟩, True.intro⟩, True.intro⟩, step314812⟩, step314813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314814 : Forces 13 101 13 [1,7,9,10,5,0,0,3,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step314815 : Forces 13 101 13 [1,7,9,10,5,12,0,3,11,0,4,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step314816 : Forces 13 101 13 [1,7,9,10,5,0,12,3,11,0,4,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step314817 : Forces 13 101 13 [1,7,9,10,5,0,0,3,11,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step221629 : Forces 13 101 12 [1,7,9,10,5,0,0,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step314814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314815⟩, step314816⟩, True.intro⟩, True.intro⟩, step314817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221630 : Forces 13 101 12 [1,7,9,10,5,0,0,3,0,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step143722 : Forces 13 101 11 [1,7,9,10,5,0,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221627⟩, step221628⟩, True.intro⟩, step221629⟩, step221630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221631 : Forces 13 101 12 [1,7,9,0,5,10,0,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step221632 : Forces 13 101 12 [1,7,9,11,5,10,0,3,0,0,4,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step314818 : Forces 13 101 13 [1,7,9,0,5,10,11,3,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step314819 : Forces 13 101 13 [1,7,9,12,5,10,11,3,0,0,4,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step314820 : Forces 13 101 13 [1,7,9,0,5,10,11,3,12,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step314821 : Forces 13 101 13 [1,7,9,0,5,10,11,3,0,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step221633 : Forces 13 101 12 [1,7,9,0,5,10,11,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step314818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step314819⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314820⟩, step314821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314822 : Forces 13 101 13 [1,7,9,0,5,10,0,3,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step314823 : Forces 13 101 13 [1,7,9,12,5,10,0,3,11,0,4,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step314824 : Forces 13 101 13 [1,7,9,0,5,10,12,3,11,0,4,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step314825 : Forces 13 101 13 [1,7,9,0,5,10,0,3,11,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step221634 : Forces 13 101 12 [1,7,9,0,5,10,0,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step314822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step314823⟩, True.intro⟩, True.intro⟩, step314824⟩, True.intro⟩, True.intro⟩, step314825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221635 : Forces 13 101 12 [1,7,9,0,5,10,0,3,0,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step143723 : Forces 13 101 11 [1,7,9,0,5,10,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step221632⟩, True.intro⟩, True.intro⟩, step221633⟩, True.intro⟩, step221634⟩, step221635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221636 : Forces 13 101 12 [1,7,9,0,5,0,10,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step221637 : Forces 13 101 12 [1,7,9,11,5,0,10,3,0,0,4,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step221638 : Forces 13 101 12 [1,7,9,0,5,11,10,3,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step314826 : Forces 13 101 13 [1,7,9,0,5,0,10,3,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step314827 : Forces 13 101 13 [1,7,9,12,5,0,10,3,11,0,4,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step314828 : Forces 13 101 13 [1,7,9,0,5,12,10,3,11,0,4,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step314829 : Forces 13 101 13 [1,7,9,0,5,0,10,3,11,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step221639 : Forces 13 101 12 [1,7,9,0,5,0,10,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step314826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step314827⟩, True.intro⟩, step314828⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221640 : Forces 13 101 12 [1,7,9,0,5,0,10,3,0,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step143724 : Forces 13 101 11 [1,7,9,0,5,0,10,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step221637⟩, True.intro⟩, step221638⟩, True.intro⟩, True.intro⟩, step221639⟩, step221640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221641 : Forces 13 101 12 [1,7,9,0,5,0,0,3,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step221642 : Forces 13 101 12 [1,7,9,11,5,0,0,3,10,0,4,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step221643 : Forces 13 101 12 [1,7,9,0,5,11,0,3,10,0,4,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step314830 : Forces 13 101 13 [1,7,9,0,5,0,11,3,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step314831 : Forces 13 101 13 [1,7,9,12,5,0,11,3,10,0,4,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step314832 : Forces 13 101 13 [1,7,9,0,5,12,11,3,10,0,4,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step314833 : Forces 13 101 13 [1,7,9,0,5,0,11,3,10,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step221644 : Forces 13 101 12 [1,7,9,0,5,0,11,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step314830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step314831⟩, True.intro⟩, step314832⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221645 : Forces 13 101 12 [1,7,9,0,5,0,0,3,10,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step143725 : Forces 13 101 11 [1,7,9,0,5,0,0,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step221641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step221642⟩, True.intro⟩, step221643⟩, step221644⟩, True.intro⟩, True.intro⟩, step221645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143726 : Forces 13 101 11 [1,7,9,0,5,0,0,3,0,10,4,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step82950 : Forces 13 101 10 [1,7,9,0,5,0,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step143721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143722⟩, True.intro⟩, step143723⟩, step143724⟩, True.intro⟩, step143725⟩, step143726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143727 : Forces 13 101 11 [1,7,0,9,5,0,0,3,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step221646 : Forces 13 101 12 [1,7,10,9,5,0,0,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step221647 : Forces 13 101 12 [1,7,10,9,5,11,0,3,0,0,4,2] [] Required := by
  refine priced 10001 [(335,p 0x1964c4a0992730839441c8),(439,p 0xcb262504c939841ca),(105,p 0xcb2625044839841ca),(167,p 0x65525282241cc),(460,p 0x65325282241cc),(42,p 0x5294)] ?_
  decide +kernel

theorem step221648 : Forces 13 101 12 [1,7,10,9,5,0,11,3,0,0,4,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step221649 : Forces 13 101 12 [1,7,10,9,5,0,0,3,11,0,4,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step221650 : Forces 13 101 12 [1,7,10,9,5,0,0,3,0,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step143728 : Forces 13 101 11 [1,7,10,9,5,0,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221647⟩, step221648⟩, True.intro⟩, step221649⟩, step221650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221651 : Forces 13 101 12 [1,7,0,9,5,10,0,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step221652 : Forces 13 101 12 [1,7,11,9,5,10,0,3,0,0,4,2] [] Required := by
  refine priced 9999 [(833,p 0x1964c4a0992730839439c8),(834,p 0x65325282239cc)] ?_
  decide +kernel

theorem step221653 : Forces 13 101 12 [1,7,0,9,5,10,11,3,0,0,4,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step221654 : Forces 13 101 12 [1,7,0,9,5,10,0,3,11,0,4,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step221655 : Forces 13 101 12 [1,7,0,9,5,10,0,3,0,11,4,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step143729 : Forces 13 101 11 [1,7,0,9,5,10,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221652⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221653⟩, True.intro⟩, step221654⟩, step221655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221656 : Forces 13 101 12 [1,7,0,9,5,0,10,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step314834 : Forces 13 101 13 [1,7,11,9,5,0,10,3,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step314835 : Forces 13 101 13 [1,7,11,9,5,12,10,3,0,0,4,2] [] Required := by
  refine collision 2 5 5 8 25 ?_
  decide +kernel

theorem step314836 : Forces 13 101 13 [1,7,11,9,5,0,10,3,12,0,4,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step314837 : Forces 13 101 13 [1,7,11,9,5,0,10,3,0,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step221657 : Forces 13 101 12 [1,7,11,9,5,0,10,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step314834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314835⟩, True.intro⟩, True.intro⟩, step314836⟩, step314837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314838 : Forces 13 101 13 [1,7,0,9,5,11,10,3,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step314839 : Forces 13 101 13 [1,7,12,9,5,11,10,3,0,0,4,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step314840 : Forces 13 101 13 [1,7,0,9,5,11,10,3,12,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step314841 : Forces 13 101 13 [1,7,0,9,5,11,10,3,0,12,4,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step221658 : Forces 13 101 12 [1,7,0,9,5,11,10,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step314838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314839⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314840⟩, step314841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221659 : Forces 13 101 12 [1,7,0,9,5,0,10,3,11,0,4,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step314842 : Forces 13 101 13 [1,7,0,9,5,0,10,3,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step447819 : Forces 13 101 17 [1,7,12,9,5,0,10,3,0,11,4,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step447820 : Forces 13 101 17 [1,7,12,9,5,16,10,3,0,11,4,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step447821 : Forces 13 101 17 [1,7,12,9,5,0,10,3,16,11,4,2] [] Required := by
  refine collision 1 5 8 12 33 ?_
  decide +kernel

theorem step440462 : Forces 13 101 16 [1,7,12,9,5,0,10,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step447819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447820⟩, True.intro⟩, True.intro⟩, step447821⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422705 : Forces 13 101 15 [1,7,12,9,5,0,10,3,0,11,4,2] [] Required := by
  refine advance 9 11 ?_ step440462
  decide +kernel

theorem step385192 : Forces 13 101 14 [1,7,12,9,5,0,10,3,0,11,4,2] [] Required := by
  refine advance 3 5 ?_ step422705
  decide +kernel

theorem step314843 : Forces 13 101 13 [1,7,12,9,5,0,10,3,0,11,4,2] [] Required := by
  refine advance 6 8 ?_ step385192
  decide +kernel

theorem step314844 : Forces 13 101 13 [1,7,0,9,5,12,10,3,0,11,4,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step314845 : Forces 13 101 13 [1,7,0,9,5,0,10,3,12,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step221660 : Forces 13 101 12 [1,7,0,9,5,0,10,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step314842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314843⟩, True.intro⟩, True.intro⟩, step314844⟩, True.intro⟩, True.intro⟩, step314845⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143730 : Forces 13 101 11 [1,7,0,9,5,0,10,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221657⟩, True.intro⟩, True.intro⟩, step221658⟩, True.intro⟩, True.intro⟩, step221659⟩, step221660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221661 : Forces 13 101 12 [1,7,0,9,5,0,0,3,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step221662 : Forces 13 101 12 [1,7,11,9,5,0,0,3,10,0,4,2] [] Required := by
  refine priced 10000 [(741,p 0x32629231482699062873103186),(370,p 0x19314918a4134483143188)] ?_
  decide +kernel

theorem step314846 : Forces 13 101 13 [1,7,0,9,5,11,0,3,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step314847 : Forces 13 101 13 [1,7,12,9,5,11,0,3,10,0,4,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520a92730939441c8),(2,p 0xc98a48c520a92730839439c8),(2,p 0x64c524629054939841ca)] ?_
  decide +kernel

theorem step314848 : Forces 13 101 13 [1,7,0,9,5,11,12,3,10,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step314849 : Forces 13 101 13 [1,7,0,9,5,11,0,3,10,12,4,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step221663 : Forces 13 101 12 [1,7,0,9,5,11,0,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step314846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314847⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314848⟩, True.intro⟩, True.intro⟩, step314849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221664 : Forces 13 101 12 [1,7,0,9,5,0,11,3,10,0,4,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step221665 : Forces 13 101 12 [1,7,0,9,5,0,0,3,10,11,4,2] [] Required := by
  refine priced 10000 [(1111,p 0x1544831431882c518828c2),(556,p 0x89a318a)] ?_
  decide +kernel

theorem step143731 : Forces 13 101 11 [1,7,0,9,5,0,0,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step221661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221662⟩, True.intro⟩, True.intro⟩, step221663⟩, step221664⟩, True.intro⟩, True.intro⟩, step221665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143732 : Forces 13 101 11 [1,7,0,9,5,0,0,3,0,10,4,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step82951 : Forces 13 101 10 [1,7,0,9,5,0,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step143727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143728⟩, True.intro⟩, True.intro⟩, step143729⟩, step143730⟩, True.intro⟩, step143731⟩, step143732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143733 : Forces 13 101 11 [1,7,0,0,5,9,0,3,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step221666 : Forces 13 101 12 [1,7,10,0,5,9,0,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step221667 : Forces 13 101 12 [1,7,10,11,5,9,0,3,0,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x1964c4a0990730839441c8)] ?_
  decide +kernel

theorem step221668 : Forces 13 101 12 [1,7,10,0,5,9,11,3,0,0,4,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step221669 : Forces 13 101 12 [1,7,10,0,5,9,0,3,11,0,4,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step221670 : Forces 13 101 12 [1,7,10,0,5,9,0,3,0,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step143734 : Forces 13 101 11 [1,7,10,0,5,9,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step221667⟩, True.intro⟩, True.intro⟩, step221668⟩, True.intro⟩, step221669⟩, step221670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221671 : Forces 13 101 12 [1,7,0,10,5,9,0,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step221672 : Forces 13 101 12 [1,7,11,10,5,9,0,3,0,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x1964c4a0990730839441c8)] ?_
  decide +kernel

theorem step221673 : Forces 13 101 12 [1,7,0,10,5,9,11,3,0,0,4,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step221674 : Forces 13 101 12 [1,7,0,10,5,9,0,3,11,0,4,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step221675 : Forces 13 101 12 [1,7,0,10,5,9,0,3,0,11,4,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step143735 : Forces 13 101 11 [1,7,0,10,5,9,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221672⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221673⟩, True.intro⟩, step221674⟩, step221675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221676 : Forces 13 101 12 [1,7,0,0,5,9,10,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step221677 : Forces 13 101 12 [1,7,11,0,5,9,10,3,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step314850 : Forces 13 101 13 [1,7,0,11,5,9,10,3,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step314851 : Forces 13 101 13 [1,7,12,11,5,9,10,3,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step314852 : Forces 13 101 13 [1,7,0,11,5,9,10,3,12,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step314853 : Forces 13 101 13 [1,7,0,11,5,9,10,3,0,12,4,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step221678 : Forces 13 101 12 [1,7,0,11,5,9,10,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step314850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314852⟩, step314853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221679 : Forces 13 101 12 [1,7,0,0,5,9,10,3,11,0,4,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step314854 : Forces 13 101 13 [1,7,0,0,5,9,10,3,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step314855 : Forces 13 101 13 [1,7,12,0,5,9,10,3,0,11,4,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step314856 : Forces 13 101 13 [1,7,0,12,5,9,10,3,0,11,4,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step314857 : Forces 13 101 13 [1,7,0,0,5,9,10,3,12,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step221680 : Forces 13 101 12 [1,7,0,0,5,9,10,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step314854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314855⟩, step314856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314857⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143736 : Forces 13 101 11 [1,7,0,0,5,9,10,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221677⟩, step221678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221679⟩, step221680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221681 : Forces 13 101 12 [1,7,0,0,5,9,0,3,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step314858 : Forces 13 101 13 [1,7,11,0,5,9,0,3,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step314859 : Forces 13 101 13 [1,7,11,12,5,9,0,3,10,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step447822 : Forces 13 101 17 [1,7,11,0,5,9,12,3,10,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step447823 : Forces 13 101 17 [1,7,11,16,5,9,12,3,10,0,4,2] [] Required := by
  refine collision 1 4 5 9 34 ?_
  decide +kernel

theorem step447824 : Forces 13 101 17 [1,7,11,0,5,9,12,3,10,16,4,2] [] Required := by
  refine collision 4 7 8 10 26 ?_
  decide +kernel

theorem step440463 : Forces 13 101 16 [1,7,11,0,5,9,12,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step447822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447823⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422706 : Forces 13 101 15 [1,7,11,0,5,9,12,3,10,0,4,2] [] Required := by
  refine advance 6 8 ?_ step440463
  decide +kernel

theorem step385193 : Forces 13 101 14 [1,7,11,0,5,9,12,3,10,0,4,2] [] Required := by
  refine advance 4 6 ?_ step422706
  decide +kernel

theorem step314860 : Forces 13 101 13 [1,7,11,0,5,9,12,3,10,0,4,2] [] Required := by
  refine advance 7 9 ?_ step385193
  decide +kernel

theorem step314861 : Forces 13 101 13 [1,7,11,0,5,9,0,3,10,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step221682 : Forces 13 101 12 [1,7,11,0,5,9,0,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step314858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step314859⟩, True.intro⟩, True.intro⟩, step314860⟩, True.intro⟩, True.intro⟩, step314861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314862 : Forces 13 101 13 [1,7,0,11,5,9,0,3,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step314863 : Forces 13 101 13 [1,7,12,11,5,9,0,3,10,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step314864 : Forces 13 101 13 [1,7,0,11,5,9,12,3,10,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step314865 : Forces 13 101 13 [1,7,0,11,5,9,0,3,10,12,4,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step221683 : Forces 13 101 12 [1,7,0,11,5,9,0,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step314862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314864⟩, True.intro⟩, True.intro⟩, step314865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221684 : Forces 13 101 12 [1,7,0,0,5,9,11,3,10,0,4,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step221685 : Forces 13 101 12 [1,7,0,0,5,9,0,3,10,11,4,2] [] Required := by
  refine priced 7 [(1,p 0x1320e610728d2c418820c2)] ?_
  decide +kernel

theorem step143737 : Forces 13 101 11 [1,7,0,0,5,9,0,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step221681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221682⟩, step221683⟩, True.intro⟩, True.intro⟩, step221684⟩, True.intro⟩, True.intro⟩, step221685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143738 : Forces 13 101 11 [1,7,0,0,5,9,0,3,0,10,4,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step82952 : Forces 13 101 10 [1,7,0,0,5,9,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step143733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143734⟩, step143735⟩, True.intro⟩, True.intro⟩, step143736⟩, True.intro⟩, step143737⟩, step143738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143739 : Forces 13 101 11 [1,7,0,0,5,0,9,3,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step221686 : Forces 13 101 12 [1,7,10,0,5,0,9,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step385194 : Forces 13 101 14 [1,7,10,11,5,0,9,3,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step385195 : Forces 13 101 14 [1,7,10,11,5,13,9,3,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step385196 : Forces 13 101 14 [1,7,10,11,5,0,9,3,13,0,4,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step385197 : Forces 13 101 14 [1,7,10,11,5,0,9,3,0,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step314866 : Forces 13 101 13 [1,7,10,11,5,0,9,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step385194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385195⟩, True.intro⟩, True.intro⟩, step385196⟩, step385197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221687 : Forces 13 101 12 [1,7,10,11,5,0,9,3,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step314866
  decide +kernel

theorem step385198 : Forces 13 101 14 [1,7,10,0,5,11,9,3,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step385199 : Forces 13 101 14 [1,7,10,13,5,11,9,3,0,0,4,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step385200 : Forces 13 101 14 [1,7,10,0,5,11,9,3,13,0,4,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step385201 : Forces 13 101 14 [1,7,10,0,5,11,9,3,0,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step314867 : Forces 13 101 13 [1,7,10,0,5,11,9,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step385198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385200⟩, step385201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221688 : Forces 13 101 12 [1,7,10,0,5,11,9,3,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step314867
  decide +kernel

theorem step385202 : Forces 13 101 14 [1,7,10,0,5,0,9,3,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step385203 : Forces 13 101 14 [1,7,10,13,5,0,9,3,11,0,4,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step385204 : Forces 13 101 14 [1,7,10,0,5,13,9,3,11,0,4,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step385205 : Forces 13 101 14 [1,7,10,0,5,0,9,3,11,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step314868 : Forces 13 101 13 [1,7,10,0,5,0,9,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step385202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385203⟩, True.intro⟩, step385204⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221689 : Forces 13 101 12 [1,7,10,0,5,0,9,3,11,0,4,2] [] Required := by
  refine advance 6 8 ?_ step314868
  decide +kernel

theorem step221690 : Forces 13 101 12 [1,7,10,0,5,0,9,3,0,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step143740 : Forces 13 101 11 [1,7,10,0,5,0,9,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step221687⟩, True.intro⟩, step221688⟩, True.intro⟩, True.intro⟩, step221689⟩, step221690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221691 : Forces 13 101 12 [1,7,0,10,5,0,9,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step385206 : Forces 13 101 14 [1,7,11,10,5,0,9,3,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step385207 : Forces 13 101 14 [1,7,11,10,5,13,9,3,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step422707 : Forces 13 101 15 [1,7,11,10,5,0,9,3,13,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step422708 : Forces 13 101 15 [1,7,11,10,5,14,9,3,13,0,4,2] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step422709 : Forces 13 101 15 [1,7,11,10,5,0,9,3,13,14,4,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step385208 : Forces 13 101 14 [1,7,11,10,5,0,9,3,13,0,4,2] [] Required := by
  refine splitGap ?_ step422707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385209 : Forces 13 101 14 [1,7,11,10,5,0,9,3,0,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step314869 : Forces 13 101 13 [1,7,11,10,5,0,9,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step385206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385207⟩, True.intro⟩, True.intro⟩, step385208⟩, step385209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221692 : Forces 13 101 12 [1,7,11,10,5,0,9,3,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step314869
  decide +kernel

theorem step385210 : Forces 13 101 14 [1,7,0,10,5,11,9,3,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step385211 : Forces 13 101 14 [1,7,13,10,5,11,9,3,0,0,4,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step385212 : Forces 13 101 14 [1,7,0,10,5,11,9,3,13,0,4,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step422710 : Forces 13 101 15 [1,7,0,10,5,11,9,3,0,13,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450746 : Forces 13 101 19 [1,7,14,10,5,11,9,3,0,13,4,2] [18] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450747 : Forces 13 101 19 [1,7,14,10,5,11,9,3,18,13,4,2] [] Required := by
  refine collision 0 5 8 12 37 ?_
  decide +kernel

theorem step450123 : Forces 13 101 18 [1,7,14,10,5,11,9,3,0,13,4,2] [] Required := by
  refine splitGap ?_ step450746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450747⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447825 : Forces 13 101 17 [1,7,14,10,5,11,9,3,0,13,4,2] [] Required := by
  refine advance 9 11 ?_ step450123
  decide +kernel

theorem step440464 : Forces 13 101 16 [1,7,14,10,5,11,9,3,0,13,4,2] [] Required := by
  refine advance 4 6 ?_ step447825
  decide +kernel

theorem step422711 : Forces 13 101 15 [1,7,14,10,5,11,9,3,0,13,4,2] [] Required := by
  refine advance 3 5 ?_ step440464
  decide +kernel

theorem step422712 : Forces 13 101 15 [1,7,0,10,5,11,9,3,14,13,4,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step385213 : Forces 13 101 14 [1,7,0,10,5,11,9,3,0,13,4,2] [] Required := by
  refine splitGap ?_ step422710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422712⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314870 : Forces 13 101 13 [1,7,0,10,5,11,9,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step385210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385211⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385212⟩, step385213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221693 : Forces 13 101 12 [1,7,0,10,5,11,9,3,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step314870
  decide +kernel

theorem step221694 : Forces 13 101 12 [1,7,0,10,5,0,9,3,11,0,4,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520628e4c9314418834518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step221695 : Forces 13 101 12 [1,7,0,10,5,0,9,3,0,11,4,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step143741 : Forces 13 101 11 [1,7,0,10,5,0,9,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221692⟩, True.intro⟩, True.intro⟩, step221693⟩, True.intro⟩, True.intro⟩, step221694⟩, step221695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221696 : Forces 13 101 12 [1,7,0,0,5,10,9,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step221697 : Forces 13 101 12 [1,7,11,0,5,10,9,3,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step385214 : Forces 13 101 14 [1,7,0,11,5,10,9,3,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step385215 : Forces 13 101 14 [1,7,13,11,5,10,9,3,0,0,4,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step385216 : Forces 13 101 14 [1,7,0,11,5,10,9,3,13,0,4,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step385217 : Forces 13 101 14 [1,7,0,11,5,10,9,3,0,13,4,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step314871 : Forces 13 101 13 [1,7,0,11,5,10,9,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step385214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385215⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385216⟩, step385217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221698 : Forces 13 101 12 [1,7,0,11,5,10,9,3,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step314871
  decide +kernel

theorem step221699 : Forces 13 101 12 [1,7,0,0,5,10,9,3,11,0,4,2] [] Required := by
  refine priced 12 [(1,p 0x326292314818a39134518828c2)] ?_
  decide +kernel

theorem step221700 : Forces 13 101 12 [1,7,0,0,5,10,9,3,0,11,4,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step143742 : Forces 13 101 11 [1,7,0,0,5,10,9,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221697⟩, step221698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221699⟩, step221700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143743 : Forces 13 101 11 [1,7,0,0,5,0,9,3,10,0,4,2] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992629134518828c2)] ?_
  decide +kernel

theorem step221701 : Forces 13 101 12 [1,7,0,0,5,0,9,3,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step385218 : Forces 13 101 14 [1,7,11,0,5,0,9,3,0,10,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step385219 : Forces 13 101 14 [1,7,11,13,5,0,9,3,0,10,4,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step385220 : Forces 13 101 14 [1,7,11,0,5,13,9,3,0,10,4,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step385221 : Forces 13 101 14 [1,7,11,0,5,0,9,3,13,10,4,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step314872 : Forces 13 101 13 [1,7,11,0,5,0,9,3,0,10,4,2] [] Required := by
  refine splitGap ?_ step385218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385219⟩, True.intro⟩, step385220⟩, True.intro⟩, True.intro⟩, step385221⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221702 : Forces 13 101 12 [1,7,11,0,5,0,9,3,0,10,4,2] [] Required := by
  refine advance 6 8 ?_ step314872
  decide +kernel

theorem step221703 : Forces 13 101 12 [1,7,0,11,5,0,9,3,0,10,4,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step221704 : Forces 13 101 12 [1,7,0,0,5,11,9,3,0,10,4,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step221705 : Forces 13 101 12 [1,7,0,0,5,0,9,3,11,10,4,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step143744 : Forces 13 101 11 [1,7,0,0,5,0,9,3,0,10,4,2] [] Required := by
  refine splitGap ?_ step221701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221702⟩, step221703⟩, True.intro⟩, step221704⟩, True.intro⟩, True.intro⟩, step221705⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82953 : Forces 13 101 10 [1,7,0,0,5,0,9,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step143739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143740⟩, step143741⟩, True.intro⟩, step143742⟩, True.intro⟩, True.intro⟩, step143743⟩, step143744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143745 : Forces 13 101 11 [1,7,0,0,5,0,0,3,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step221706 : Forces 13 101 12 [1,7,10,0,5,0,0,3,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step221707 : Forces 13 101 12 [1,7,10,11,5,0,0,3,9,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062863103186),(1,p 0x39ce)] ?_
  decide +kernel

theorem step385222 : Forces 13 101 14 [1,7,10,0,5,11,0,3,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step385223 : Forces 13 101 14 [1,7,10,13,5,11,0,3,9,0,4,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step385224 : Forces 13 101 14 [1,7,10,0,5,11,13,3,9,0,4,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step385225 : Forces 13 101 14 [1,7,10,0,5,11,0,3,9,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step314873 : Forces 13 101 13 [1,7,10,0,5,11,0,3,9,0,4,2] [] Required := by
  refine splitGap ?_ step385222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385223⟩, True.intro⟩, True.intro⟩, step385224⟩, True.intro⟩, True.intro⟩, step385225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221708 : Forces 13 101 12 [1,7,10,0,5,11,0,3,9,0,4,2] [] Required := by
  refine advance 7 9 ?_ step314873
  decide +kernel

theorem step385226 : Forces 13 101 14 [1,7,10,0,5,0,11,3,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step385227 : Forces 13 101 14 [1,7,10,13,5,0,11,3,9,0,4,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step385228 : Forces 13 101 14 [1,7,10,0,5,13,11,3,9,0,4,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step385229 : Forces 13 101 14 [1,7,10,0,5,0,11,3,9,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step314874 : Forces 13 101 13 [1,7,10,0,5,0,11,3,9,0,4,2] [] Required := by
  refine splitGap ?_ step385226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385227⟩, True.intro⟩, step385228⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221709 : Forces 13 101 12 [1,7,10,0,5,0,11,3,9,0,4,2] [] Required := by
  refine advance 7 9 ?_ step314874
  decide +kernel

theorem step221710 : Forces 13 101 12 [1,7,10,0,5,0,0,3,9,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step143746 : Forces 13 101 11 [1,7,10,0,5,0,0,3,9,0,4,2] [] Required := by
  refine splitGap ?_ step221706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step221707⟩, True.intro⟩, step221708⟩, step221709⟩, True.intro⟩, True.intro⟩, step221710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221711 : Forces 13 101 12 [1,7,0,10,5,0,0,3,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step221712 : Forces 13 101 12 [1,7,11,10,5,0,0,3,9,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062863103186),(1,p 0x39ce)] ?_
  decide +kernel

theorem step385230 : Forces 13 101 14 [1,7,0,10,5,11,0,3,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step385231 : Forces 13 101 14 [1,7,13,10,5,11,0,3,9,0,4,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step385232 : Forces 13 101 14 [1,7,0,10,5,11,13,3,9,0,4,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step385233 : Forces 13 101 14 [1,7,0,10,5,11,0,3,9,13,4,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step314875 : Forces 13 101 13 [1,7,0,10,5,11,0,3,9,0,4,2] [] Required := by
  refine splitGap ?_ step385230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385231⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385232⟩, True.intro⟩, True.intro⟩, step385233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221713 : Forces 13 101 12 [1,7,0,10,5,11,0,3,9,0,4,2] [] Required := by
  refine advance 7 9 ?_ step314875
  decide +kernel

theorem step221714 : Forces 13 101 12 [1,7,0,10,5,0,11,3,9,0,4,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520628e4c9314418834518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step221715 : Forces 13 101 12 [1,7,0,10,5,0,0,3,9,11,4,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step143747 : Forces 13 101 11 [1,7,0,10,5,0,0,3,9,0,4,2] [] Required := by
  refine splitGap ?_ step221711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221712⟩, True.intro⟩, True.intro⟩, step221713⟩, step221714⟩, True.intro⟩, True.intro⟩, step221715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221716 : Forces 13 101 12 [1,7,0,0,5,10,0,3,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step385234 : Forces 13 101 14 [1,7,11,0,5,10,0,3,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step385235 : Forces 13 101 14 [1,7,11,13,5,10,0,3,9,0,4,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step422713 : Forces 13 101 15 [1,7,11,0,5,10,13,3,9,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step422714 : Forces 13 101 15 [1,7,11,14,5,10,13,3,9,0,4,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step422715 : Forces 13 101 15 [1,7,11,0,5,10,13,3,9,14,4,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step385236 : Forces 13 101 14 [1,7,11,0,5,10,13,3,9,0,4,2] [] Required := by
  refine splitGap ?_ step422713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385237 : Forces 13 101 14 [1,7,11,0,5,10,0,3,9,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step314876 : Forces 13 101 13 [1,7,11,0,5,10,0,3,9,0,4,2] [] Required := by
  refine splitGap ?_ step385234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385235⟩, True.intro⟩, True.intro⟩, step385236⟩, True.intro⟩, True.intro⟩, step385237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221717 : Forces 13 101 12 [1,7,11,0,5,10,0,3,9,0,4,2] [] Required := by
  refine advance 7 9 ?_ step314876
  decide +kernel

theorem step385238 : Forces 13 101 14 [1,7,0,11,5,10,0,3,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step385239 : Forces 13 101 14 [1,7,13,11,5,10,0,3,9,0,4,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step385240 : Forces 13 101 14 [1,7,0,11,5,10,13,3,9,0,4,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step385241 : Forces 13 101 14 [1,7,0,11,5,10,0,3,9,13,4,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step314877 : Forces 13 101 13 [1,7,0,11,5,10,0,3,9,0,4,2] [] Required := by
  refine splitGap ?_ step385238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385240⟩, True.intro⟩, True.intro⟩, step385241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221718 : Forces 13 101 12 [1,7,0,11,5,10,0,3,9,0,4,2] [] Required := by
  refine advance 7 9 ?_ step314877
  decide +kernel

theorem step221719 : Forces 13 101 12 [1,7,0,0,5,10,11,3,9,0,4,2] [] Required := by
  refine priced 9997 [(833,p 0x326292314818a39134518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step221720 : Forces 13 101 12 [1,7,0,0,5,10,0,3,9,11,4,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step143748 : Forces 13 101 11 [1,7,0,0,5,10,0,3,9,0,4,2] [] Required := by
  refine splitGap ?_ step221716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221717⟩, step221718⟩, True.intro⟩, True.intro⟩, step221719⟩, True.intro⟩, True.intro⟩, step221720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143749 : Forces 13 101 11 [1,7,0,0,5,0,10,3,9,0,4,2] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992629134518828c2)] ?_
  decide +kernel

theorem step143750 : Forces 13 101 11 [1,7,0,0,5,0,0,3,9,10,4,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step82954 : Forces 13 101 10 [1,7,0,0,5,0,0,3,9,0,4,2] [] Required := by
  refine splitGap ?_ step143745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143746⟩, step143747⟩, True.intro⟩, step143748⟩, step143749⟩, True.intro⟩, True.intro⟩, step143750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143751 : Forces 13 101 11 [1,7,0,0,5,0,0,3,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step143752 : Forces 13 101 11 [1,7,10,0,5,0,0,3,0,9,4,2] [] Required := by
  refine priced 2 [(1,p 0x99294113463142908)] ?_
  decide +kernel

theorem step143753 : Forces 13 101 11 [1,7,0,10,5,0,0,3,0,9,4,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step143754 : Forces 13 101 11 [1,7,0,0,5,10,0,3,0,9,4,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step143755 : Forces 13 101 11 [1,7,0,0,5,0,10,3,0,9,4,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step143756 : Forces 13 101 11 [1,7,0,0,5,0,0,3,10,9,4,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step82955 : Forces 13 101 10 [1,7,0,0,5,0,0,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step143751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143752⟩, step143753⟩, True.intro⟩, step143754⟩, step143755⟩, True.intro⟩, step143756⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39812 : Forces 13 101 9 [1,7,0,0,5,0,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step82949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82950⟩, step82951⟩, True.intro⟩, step82952⟩, step82953⟩, True.intro⟩, step82954⟩, step82955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17965 : Forces 13 101 8 [1,7,0,0,5,0,0,3,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step39812
  decide +kernel

end Pure13L101
