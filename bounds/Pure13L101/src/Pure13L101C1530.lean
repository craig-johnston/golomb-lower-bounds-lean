import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step41851 : Forces 13 101 9 [1,0,4,0,6,0,0,7,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step147699 : Forces 13 101 11 [1,8,4,0,6,0,0,7,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step147700 : Forces 13 101 11 [1,8,4,10,6,0,0,7,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step225595 : Forces 13 101 12 [1,8,4,0,6,10,0,7,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step225596 : Forces 13 101 12 [1,8,4,11,6,10,0,7,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step424469 : Forces 13 101 15 [1,8,4,0,6,10,11,7,0,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step424470 : Forces 13 101 15 [1,8,4,14,6,10,11,7,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step424471 : Forces 13 101 15 [1,8,4,0,6,10,11,7,14,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step424472 : Forces 13 101 15 [1,8,4,0,6,10,11,7,0,14,3,2] [] Required := by
  refine priced 2 [(1,p 0x132528122106)] ?_
  decide +kernel

theorem step387632 : Forces 13 101 14 [1,8,4,0,6,10,11,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step424469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424471⟩, step424472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318715 : Forces 13 101 13 [1,8,4,0,6,10,11,7,0,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387632
  decide +kernel

theorem step225597 : Forces 13 101 12 [1,8,4,0,6,10,11,7,0,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318715
  decide +kernel

theorem step424473 : Forces 13 101 15 [1,8,4,0,6,10,0,7,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step424474 : Forces 13 101 15 [1,8,4,14,6,10,0,7,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step441471 : Forces 13 101 16 [1,8,4,0,6,10,14,7,11,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step441472 : Forces 13 101 16 [1,8,4,15,6,10,14,7,11,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step441473 : Forces 13 101 16 [1,8,4,0,6,10,14,7,11,15,3,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step424475 : Forces 13 101 15 [1,8,4,0,6,10,14,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step441471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441472⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424476 : Forces 13 101 15 [1,8,4,0,6,10,0,7,11,14,3,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step387633 : Forces 13 101 14 [1,8,4,0,6,10,0,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step424473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424474⟩, True.intro⟩, True.intro⟩, step424475⟩, True.intro⟩, True.intro⟩, step424476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318716 : Forces 13 101 13 [1,8,4,0,6,10,0,7,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387633
  decide +kernel

theorem step225598 : Forces 13 101 12 [1,8,4,0,6,10,0,7,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318716
  decide +kernel

theorem step225599 : Forces 13 101 12 [1,8,4,0,6,10,0,7,0,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step147701 : Forces 13 101 11 [1,8,4,0,6,10,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step225595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225596⟩, True.intro⟩, True.intro⟩, step225597⟩, True.intro⟩, step225598⟩, step225599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225600 : Forces 13 101 12 [1,8,4,0,6,0,10,7,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step225601 : Forces 13 101 12 [1,8,4,11,6,0,10,7,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step225602 : Forces 13 101 12 [1,8,4,0,6,11,10,7,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step424477 : Forces 13 101 15 [1,8,4,0,6,0,10,7,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step424478 : Forces 13 101 15 [1,8,4,14,6,0,10,7,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step441474 : Forces 13 101 16 [1,8,4,0,6,14,10,7,11,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step441475 : Forces 13 101 16 [1,8,4,15,6,14,10,7,11,0,3,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step441476 : Forces 13 101 16 [1,8,4,0,6,14,10,7,11,15,3,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step424479 : Forces 13 101 15 [1,8,4,0,6,14,10,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step441474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424480 : Forces 13 101 15 [1,8,4,0,6,0,10,7,11,14,3,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step387634 : Forces 13 101 14 [1,8,4,0,6,0,10,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step424477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424478⟩, True.intro⟩, step424479⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318717 : Forces 13 101 13 [1,8,4,0,6,0,10,7,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387634
  decide +kernel

theorem step225603 : Forces 13 101 12 [1,8,4,0,6,0,10,7,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318717
  decide +kernel

theorem step225604 : Forces 13 101 12 [1,8,4,0,6,0,10,7,0,11,3,2] [] Required := by
  refine priced 10000 [(1429,p 0x992940f18c5162106),(1428,p 0x264a503463142908),(1429,p 0x99294063182108),(1428,p 0x1294863182108)] ?_
  decide +kernel

theorem step147702 : Forces 13 101 11 [1,8,4,0,6,0,10,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step225600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225601⟩, True.intro⟩, step225602⟩, True.intro⟩, True.intro⟩, step225603⟩, step225604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225605 : Forces 13 101 12 [1,8,4,0,6,0,0,7,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step225606 : Forces 13 101 12 [1,8,4,11,6,0,0,7,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step225607 : Forces 13 101 12 [1,8,4,0,6,11,0,7,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step424481 : Forces 13 101 15 [1,8,4,0,6,0,11,7,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step424482 : Forces 13 101 15 [1,8,4,14,6,0,11,7,10,0,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step441477 : Forces 13 101 16 [1,8,4,0,6,14,11,7,10,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step441478 : Forces 13 101 16 [1,8,4,15,6,14,11,7,10,0,3,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step441479 : Forces 13 101 16 [1,8,4,0,6,14,11,7,10,15,3,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step424483 : Forces 13 101 15 [1,8,4,0,6,14,11,7,10,0,3,2] [] Required := by
  refine splitGap ?_ step441477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441478⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424484 : Forces 13 101 15 [1,8,4,0,6,0,11,7,10,14,3,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step387635 : Forces 13 101 14 [1,8,4,0,6,0,11,7,10,0,3,2] [] Required := by
  refine splitGap ?_ step424481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424482⟩, True.intro⟩, step424483⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318718 : Forces 13 101 13 [1,8,4,0,6,0,11,7,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387635
  decide +kernel

theorem step225608 : Forces 13 101 12 [1,8,4,0,6,0,11,7,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318718
  decide +kernel

theorem step225609 : Forces 13 101 12 [1,8,4,0,6,0,0,7,10,11,3,2] [] Required := by
  refine priced 10000 [(2500,p 0x44d18c5162106),(833,p 0x113463142108),(1667,p 0x4463182108)] ?_
  decide +kernel

theorem step147703 : Forces 13 101 11 [1,8,4,0,6,0,0,7,10,0,3,2] [] Required := by
  refine splitGap ?_ step225605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225606⟩, True.intro⟩, step225607⟩, step225608⟩, True.intro⟩, True.intro⟩, step225609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147704 : Forces 13 101 11 [1,8,4,0,6,0,0,7,0,10,3,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step86362 : Forces 13 101 10 [1,8,4,0,6,0,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step147699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147700⟩, True.intro⟩, step147701⟩, step147702⟩, True.intro⟩, step147703⟩, step147704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41852 : Forces 13 101 9 [1,8,4,0,6,0,0,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step86362
  decide +kernel

theorem step41853 : Forces 13 101 9 [1,0,4,8,6,0,0,7,0,0,3,2] [] Required := by
  refine priced 10001 [(64,p 0x32c9894174c8314418820c3162882),(385,p 0x32c989417448314398818c3162882),(64,p 0x32c989415448314398818c3162882),(705,p 0x32c929413447314318818c3162882),(64,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step86363 : Forces 13 101 10 [1,0,4,0,6,8,0,7,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step86364 : Forces 13 101 10 [1,9,4,0,6,8,0,7,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step86365 : Forces 13 101 10 [1,0,4,9,6,8,0,7,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step147705 : Forces 13 101 11 [1,0,4,0,6,8,9,7,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step147706 : Forces 13 101 11 [1,10,4,0,6,8,9,7,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step147707 : Forces 13 101 11 [1,0,4,10,6,8,9,7,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step147708 : Forces 13 101 11 [1,0,4,0,6,8,9,7,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step225610 : Forces 13 101 12 [1,0,4,0,6,8,9,7,0,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step225611 : Forces 13 101 12 [1,11,4,0,6,8,9,7,0,10,3,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step225612 : Forces 13 101 12 [1,0,4,11,6,8,9,7,0,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step225613 : Forces 13 101 12 [1,0,4,0,6,8,9,7,11,10,3,2] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step147709 : Forces 13 101 11 [1,0,4,0,6,8,9,7,0,10,3,2] [] Required := by
  refine splitGap ?_ step225610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225611⟩, True.intro⟩, step225612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225613⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86366 : Forces 13 101 10 [1,0,4,0,6,8,9,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step147705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147706⟩, True.intro⟩, step147707⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147708⟩, step147709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147710 : Forces 13 101 11 [1,0,4,0,6,8,0,7,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step147711 : Forces 13 101 11 [1,10,4,0,6,8,0,7,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step147712 : Forces 13 101 11 [1,0,4,10,6,8,0,7,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step225614 : Forces 13 101 12 [1,0,4,0,6,8,10,7,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step225615 : Forces 13 101 12 [1,11,4,0,6,8,10,7,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step225616 : Forces 13 101 12 [1,0,4,11,6,8,10,7,9,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step225617 : Forces 13 101 12 [1,0,4,0,6,8,10,7,9,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step147713 : Forces 13 101 11 [1,0,4,0,6,8,10,7,9,0,3,2] [] Required := by
  refine splitGap ?_ step225614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225615⟩, True.intro⟩, step225616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147714 : Forces 13 101 11 [1,0,4,0,6,8,0,7,9,10,3,2] [] Required := by
  refine priced 10000 [(833,p 0x1320e610728d1883122082),(834,p 0x890730b10830e1882),(833,p 0x39ce10840a1082)] ?_
  decide +kernel

theorem step86367 : Forces 13 101 10 [1,0,4,0,6,8,0,7,9,0,3,2] [] Required := by
  refine splitGap ?_ step147710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147711⟩, True.intro⟩, step147712⟩, True.intro⟩, True.intro⟩, step147713⟩, True.intro⟩, True.intro⟩, step147714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86368 : Forces 13 101 10 [1,0,4,0,6,8,0,7,0,9,3,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step41854 : Forces 13 101 9 [1,0,4,0,6,8,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step86363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86364⟩, True.intro⟩, step86365⟩, True.intro⟩, True.intro⟩, step86366⟩, True.intro⟩, step86367⟩, step86368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86369 : Forces 13 101 10 [1,0,4,0,6,0,8,7,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step225618 : Forces 13 101 12 [1,9,4,0,6,0,8,7,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step225619 : Forces 13 101 12 [1,9,4,11,6,0,8,7,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step318719 : Forces 13 101 13 [1,9,4,0,6,11,8,7,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step318720 : Forces 13 101 13 [1,9,4,12,6,11,8,7,0,0,3,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step318721 : Forces 13 101 13 [1,9,4,0,6,11,8,7,12,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step318722 : Forces 13 101 13 [1,9,4,0,6,11,8,7,0,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step225620 : Forces 13 101 12 [1,9,4,0,6,11,8,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step318719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318721⟩, step318722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318723 : Forces 13 101 13 [1,9,4,0,6,0,8,7,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step318724 : Forces 13 101 13 [1,9,4,12,6,0,8,7,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step318725 : Forces 13 101 13 [1,9,4,0,6,12,8,7,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step318726 : Forces 13 101 13 [1,9,4,0,6,0,8,7,11,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step225621 : Forces 13 101 12 [1,9,4,0,6,0,8,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step318723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318724⟩, True.intro⟩, step318725⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225622 : Forces 13 101 12 [1,9,4,0,6,0,8,7,0,11,3,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step147715 : Forces 13 101 11 [1,9,4,0,6,0,8,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step225618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225619⟩, True.intro⟩, step225620⟩, True.intro⟩, True.intro⟩, step225621⟩, step225622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86370 : Forces 13 101 10 [1,9,4,0,6,0,8,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step147715
  decide +kernel

theorem step86371 : Forces 13 101 10 [1,0,4,9,6,0,8,7,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step86372 : Forces 13 101 10 [1,0,4,0,6,9,8,7,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step147716 : Forces 13 101 11 [1,0,4,0,6,0,8,7,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step147717 : Forces 13 101 11 [1,10,4,0,6,0,8,7,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step147718 : Forces 13 101 11 [1,0,4,10,6,0,8,7,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step147719 : Forces 13 101 11 [1,0,4,0,6,10,8,7,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step147720 : Forces 13 101 11 [1,0,4,0,6,0,8,7,9,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step86373 : Forces 13 101 10 [1,0,4,0,6,0,8,7,9,0,3,2] [] Required := by
  refine splitGap ?_ step147716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147717⟩, True.intro⟩, step147718⟩, True.intro⟩, step147719⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147721 : Forces 13 101 11 [1,0,4,0,6,0,8,7,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step147722 : Forces 13 101 11 [1,10,4,0,6,0,8,7,0,9,3,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step147723 : Forces 13 101 11 [1,0,4,10,6,0,8,7,0,9,3,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step225623 : Forces 13 101 12 [1,0,4,0,6,10,8,7,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step225624 : Forces 13 101 12 [1,11,4,0,6,10,8,7,0,9,3,2] [] Required := by
  refine collision 0 2 9 11 12 ?_
  decide +kernel

theorem step225625 : Forces 13 101 12 [1,0,4,11,6,10,8,7,0,9,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step225626 : Forces 13 101 12 [1,0,4,0,6,10,8,7,11,9,3,2] [] Required := by
  refine collision 5 8 8 12 25 ?_
  decide +kernel

theorem step147724 : Forces 13 101 11 [1,0,4,0,6,10,8,7,0,9,3,2] [] Required := by
  refine splitGap ?_ step225623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225624⟩, True.intro⟩, step225625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225626⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147725 : Forces 13 101 11 [1,0,4,0,6,0,8,7,10,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step86374 : Forces 13 101 10 [1,0,4,0,6,0,8,7,0,9,3,2] [] Required := by
  refine splitGap ?_ step147721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147722⟩, True.intro⟩, step147723⟩, True.intro⟩, step147724⟩, True.intro⟩, True.intro⟩, step147725⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41855 : Forces 13 101 9 [1,0,4,0,6,0,8,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step86369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86370⟩, True.intro⟩, step86371⟩, True.intro⟩, step86372⟩, True.intro⟩, True.intro⟩, step86373⟩, step86374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86375 : Forces 13 101 10 [1,0,4,0,6,0,0,7,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f1483162882),(1,p 0x1931492688e628d1083122082),(1,p 0xc52889e318a14840e1882)] ?_
  decide +kernel

theorem step225627 : Forces 13 101 12 [1,9,4,0,6,0,0,7,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step225628 : Forces 13 101 12 [1,9,4,11,6,0,0,7,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step318727 : Forces 13 101 13 [1,9,4,0,6,11,0,7,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step318728 : Forces 13 101 13 [1,9,4,12,6,11,0,7,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step448340 : Forces 13 101 17 [1,9,4,0,6,11,12,7,8,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448341 : Forces 13 101 17 [1,9,4,16,6,11,12,7,8,0,3,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step448342 : Forces 13 101 17 [1,9,4,0,6,11,12,7,8,16,3,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step441480 : Forces 13 101 16 [1,9,4,0,6,11,12,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step448340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448341⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424485 : Forces 13 101 15 [1,9,4,0,6,11,12,7,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step441480
  decide +kernel

theorem step387636 : Forces 13 101 14 [1,9,4,0,6,11,12,7,8,0,3,2] [] Required := by
  refine advance 0 3 ?_ step424485
  decide +kernel

theorem step318729 : Forces 13 101 13 [1,9,4,0,6,11,12,7,8,0,3,2] [] Required := by
  refine advance 1 3 ?_ step387636
  decide +kernel

theorem step318730 : Forces 13 101 13 [1,9,4,0,6,11,0,7,8,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step225629 : Forces 13 101 12 [1,9,4,0,6,11,0,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step318727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318728⟩, True.intro⟩, True.intro⟩, step318729⟩, True.intro⟩, True.intro⟩, step318730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318731 : Forces 13 101 13 [1,9,4,0,6,0,11,7,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step318732 : Forces 13 101 13 [1,9,4,12,6,0,11,7,8,0,3,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step318733 : Forces 13 101 13 [1,9,4,0,6,12,11,7,8,0,3,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step318734 : Forces 13 101 13 [1,9,4,0,6,0,11,7,8,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step225630 : Forces 13 101 12 [1,9,4,0,6,0,11,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step318731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318732⟩, True.intro⟩, step318733⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225631 : Forces 13 101 12 [1,9,4,0,6,0,0,7,8,11,3,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step147726 : Forces 13 101 11 [1,9,4,0,6,0,0,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step225627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225628⟩, True.intro⟩, step225629⟩, step225630⟩, True.intro⟩, True.intro⟩, step225631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86376 : Forces 13 101 10 [1,9,4,0,6,0,0,7,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step147726
  decide +kernel

theorem step86377 : Forces 13 101 10 [1,0,4,9,6,0,0,7,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step86378 : Forces 13 101 10 [1,0,4,0,6,9,0,7,8,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step147727 : Forces 13 101 11 [1,0,4,0,6,0,9,7,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step147728 : Forces 13 101 11 [1,10,4,0,6,0,9,7,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step147729 : Forces 13 101 11 [1,0,4,10,6,0,9,7,8,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step147730 : Forces 13 101 11 [1,0,4,0,6,10,9,7,8,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step147731 : Forces 13 101 11 [1,0,4,0,6,0,9,7,8,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step86379 : Forces 13 101 10 [1,0,4,0,6,0,9,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step147727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147728⟩, True.intro⟩, step147729⟩, True.intro⟩, step147730⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86380 : Forces 13 101 10 [1,0,4,0,6,0,0,7,8,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step41856 : Forces 13 101 9 [1,0,4,0,6,0,0,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step86375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86376⟩, True.intro⟩, step86377⟩, True.intro⟩, step86378⟩, step86379⟩, True.intro⟩, True.intro⟩, step86380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86381 : Forces 13 101 10 [1,0,4,0,6,0,0,7,0,8,3,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step86382 : Forces 13 101 10 [1,9,4,0,6,0,0,7,0,8,3,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step86383 : Forces 13 101 10 [1,0,4,9,6,0,0,7,0,8,3,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step147732 : Forces 13 101 11 [1,0,4,0,6,9,0,7,0,8,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step147733 : Forces 13 101 11 [1,10,4,0,6,9,0,7,0,8,3,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step147734 : Forces 13 101 11 [1,0,4,10,6,9,0,7,0,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step318735 : Forces 13 101 13 [1,0,4,0,6,9,10,7,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step318736 : Forces 13 101 13 [1,12,4,0,6,9,10,7,0,8,3,2] [] Required := by
  refine collision 0 2 9 12 13 ?_
  decide +kernel

theorem step318737 : Forces 13 101 13 [1,0,4,12,6,9,10,7,0,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e2526162882),(1,p 0x324a502527122082),(1,p 0x1325280e1882)] ?_
  decide +kernel

theorem step318738 : Forces 13 101 13 [1,0,4,0,6,9,10,7,12,8,3,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step225632 : Forces 13 101 12 [1,0,4,0,6,9,10,7,0,8,3,2] [] Required := by
  refine splitGap ?_ step318735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318736⟩, True.intro⟩, step318737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147735 : Forces 13 101 11 [1,0,4,0,6,9,10,7,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step225632
  decide +kernel

theorem step147736 : Forces 13 101 11 [1,0,4,0,6,9,0,7,10,8,3,2] [] Required := by
  refine priced 10000 [(833,p 0x1320e610728d1883122082),(834,p 0x890730b10830e1882),(833,p 0x39ce10840a1082)] ?_
  decide +kernel

theorem step86384 : Forces 13 101 10 [1,0,4,0,6,9,0,7,0,8,3,2] [] Required := by
  refine splitGap ?_ step147732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147733⟩, True.intro⟩, step147734⟩, True.intro⟩, True.intro⟩, step147735⟩, True.intro⟩, step147736⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147737 : Forces 13 101 11 [1,0,4,0,6,0,9,7,0,8,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step147738 : Forces 13 101 11 [1,10,4,0,6,0,9,7,0,8,3,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step147739 : Forces 13 101 11 [1,0,4,10,6,0,9,7,0,8,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step147740 : Forces 13 101 11 [1,0,4,0,6,10,9,7,0,8,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step147741 : Forces 13 101 11 [1,0,4,0,6,0,9,7,10,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step86385 : Forces 13 101 10 [1,0,4,0,6,0,9,7,0,8,3,2] [] Required := by
  refine splitGap ?_ step147737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147738⟩, True.intro⟩, step147739⟩, True.intro⟩, step147740⟩, True.intro⟩, True.intro⟩, step147741⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86386 : Forces 13 101 10 [1,0,4,0,6,0,0,7,9,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step41857 : Forces 13 101 9 [1,0,4,0,6,0,0,7,0,8,3,2] [] Required := by
  refine splitGap ?_ step86381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86382⟩, True.intro⟩, step86383⟩, True.intro⟩, step86384⟩, step86385⟩, True.intro⟩, step86386⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19030 : Forces 13 101 8 [1,0,4,0,6,0,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step41851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41852⟩, True.intro⟩, step41853⟩, True.intro⟩, step41854⟩, step41855⟩, True.intro⟩, step41856⟩, step41857⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
