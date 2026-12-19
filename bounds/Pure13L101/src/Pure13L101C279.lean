import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25882 : Forces 13 101 9 [1,4,0,0,2,0,0,7,0,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step109024 : Forces 13 101 11 [1,4,8,0,2,0,0,7,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step109025 : Forces 13 101 11 [1,4,8,10,2,0,0,7,0,0,6,3] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step109026 : Forces 13 101 11 [1,4,8,0,2,10,0,7,0,0,6,3] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step175681 : Forces 13 101 12 [1,4,8,0,2,0,10,7,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step175682 : Forces 13 101 12 [1,4,8,11,2,0,10,7,0,0,6,3] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step175683 : Forces 13 101 12 [1,4,8,0,2,11,10,7,0,0,6,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step406290 : Forces 13 101 15 [1,4,8,0,2,0,10,7,11,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step406291 : Forces 13 101 15 [1,4,8,14,2,0,10,7,11,0,6,3] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step433115 : Forces 13 101 16 [1,4,8,0,2,14,10,7,11,0,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step433116 : Forces 13 101 16 [1,4,8,15,2,14,10,7,11,0,6,3] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step433117 : Forces 13 101 16 [1,4,8,0,2,14,10,7,11,15,6,3] [] Required := by
  refine collision 5 7 9 12 24 ?_
  decide +kernel

theorem step406292 : Forces 13 101 15 [1,4,8,0,2,14,10,7,11,0,6,3] [] Required := by
  refine splitGap ?_ step433115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433116⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step433118 : Forces 13 101 16 [1,4,8,0,2,0,10,7,11,14,6,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step433119 : Forces 13 101 16 [1,4,8,15,2,0,10,7,11,14,6,3] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step433120 : Forces 13 101 16 [1,4,8,0,2,15,10,7,11,14,6,3] [] Required := by
  refine collision 4 8 8 12 34 ?_
  decide +kernel

theorem step406293 : Forces 13 101 15 [1,4,8,0,2,0,10,7,11,14,6,3] [] Required := by
  refine splitGap ?_ step433118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433119⟩, True.intro⟩, step433120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353850 : Forces 13 101 14 [1,4,8,0,2,0,10,7,11,0,6,3] [] Required := by
  refine splitGap ?_ step406290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406291⟩, True.intro⟩, step406292⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263720 : Forces 13 101 13 [1,4,8,0,2,0,10,7,11,0,6,3] [] Required := by
  refine advance 0 3 ?_ step353850
  decide +kernel

theorem step175684 : Forces 13 101 12 [1,4,8,0,2,0,10,7,11,0,6,3] [] Required := by
  refine advance 1 3 ?_ step263720
  decide +kernel

theorem step175685 : Forces 13 101 12 [1,4,8,0,2,0,10,7,0,11,6,3] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step109027 : Forces 13 101 11 [1,4,8,0,2,0,10,7,0,0,6,3] [] Required := by
  refine splitGap ?_ step175681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175682⟩, True.intro⟩, step175683⟩, True.intro⟩, True.intro⟩, step175684⟩, step175685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175686 : Forces 13 101 12 [1,4,8,0,2,0,0,7,10,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step175687 : Forces 13 101 12 [1,4,8,11,2,0,0,7,10,0,6,3] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step175688 : Forces 13 101 12 [1,4,8,0,2,11,0,7,10,0,6,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step406294 : Forces 13 101 15 [1,4,8,0,2,0,11,7,10,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step406295 : Forces 13 101 15 [1,4,8,14,2,0,11,7,10,0,6,3] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step433121 : Forces 13 101 16 [1,4,8,0,2,14,11,7,10,0,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step433122 : Forces 13 101 16 [1,4,8,15,2,14,11,7,10,0,6,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step433123 : Forces 13 101 16 [1,4,8,0,2,14,11,7,10,15,6,3] [] Required := by
  refine collision 4 8 8 12 34 ?_
  decide +kernel

theorem step406296 : Forces 13 101 15 [1,4,8,0,2,14,11,7,10,0,6,3] [] Required := by
  refine splitGap ?_ step433121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step433124 : Forces 13 101 16 [1,4,8,0,2,0,11,7,10,14,6,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step433125 : Forces 13 101 16 [1,4,8,15,2,0,11,7,10,14,6,3] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step433126 : Forces 13 101 16 [1,4,8,0,2,15,11,7,10,14,6,3] [] Required := by
  refine collision 5 8 8 12 33 ?_
  decide +kernel

theorem step406297 : Forces 13 101 15 [1,4,8,0,2,0,11,7,10,14,6,3] [] Required := by
  refine splitGap ?_ step433124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433125⟩, True.intro⟩, step433126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353851 : Forces 13 101 14 [1,4,8,0,2,0,11,7,10,0,6,3] [] Required := by
  refine splitGap ?_ step406294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406295⟩, True.intro⟩, step406296⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263721 : Forces 13 101 13 [1,4,8,0,2,0,11,7,10,0,6,3] [] Required := by
  refine advance 0 3 ?_ step353851
  decide +kernel

theorem step175689 : Forces 13 101 12 [1,4,8,0,2,0,11,7,10,0,6,3] [] Required := by
  refine advance 1 3 ?_ step263721
  decide +kernel

theorem step175690 : Forces 13 101 12 [1,4,8,0,2,0,0,7,10,11,6,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step109028 : Forces 13 101 11 [1,4,8,0,2,0,0,7,10,0,6,3] [] Required := by
  refine splitGap ?_ step175686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175687⟩, True.intro⟩, step175688⟩, step175689⟩, True.intro⟩, True.intro⟩, step175690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109029 : Forces 13 101 11 [1,4,8,0,2,0,0,7,0,10,6,3] [] Required := by
  refine priced 2 [(1,p 0x99294113463142908)] ?_
  decide +kernel

theorem step56946 : Forces 13 101 10 [1,4,8,0,2,0,0,7,0,0,6,3] [] Required := by
  refine splitGap ?_ step109024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109025⟩, True.intro⟩, step109026⟩, step109027⟩, True.intro⟩, step109028⟩, step109029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25883 : Forces 13 101 9 [1,4,8,0,2,0,0,7,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step56946
  decide +kernel

theorem step25884 : Forces 13 101 9 [1,4,0,8,2,0,0,7,0,0,6,3] [] Required := by
  refine priced 10000 [(278,p 0x32c9894154c831441882c518828c2),(278,p 0x32c98941344831439882c518828c2),(555,p 0x32c96941344831439882c518828c2),(278,p 0xa52879a318a)] ?_
  decide +kernel

theorem step175691 : Forces 13 101 12 [1,4,0,0,2,8,0,7,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step263722 : Forces 13 101 13 [1,4,11,0,2,8,0,7,0,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step263723 : Forces 13 101 13 [1,4,11,12,2,8,0,7,0,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step353852 : Forces 13 101 14 [1,4,11,0,2,8,12,7,0,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step353853 : Forces 13 101 14 [1,4,11,13,2,8,12,7,0,0,6,3] [] Required := by
  refine collision 0 4 4 8 29 ?_
  decide +kernel

theorem step353854 : Forces 13 101 14 [1,4,11,0,2,8,12,7,13,0,6,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step353855 : Forces 13 101 14 [1,4,11,0,2,8,12,7,0,13,6,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step263724 : Forces 13 101 13 [1,4,11,0,2,8,12,7,0,0,6,3] [] Required := by
  refine splitGap ?_ step353852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353853⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353854⟩, step353855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353856 : Forces 13 101 14 [1,4,11,0,2,8,0,7,12,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step353857 : Forces 13 101 14 [1,4,11,13,2,8,0,7,12,0,6,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step406298 : Forces 13 101 15 [1,4,11,0,2,8,13,7,12,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step406299 : Forces 13 101 15 [1,4,11,14,2,8,13,7,12,0,6,3] [] Required := by
  refine collision 0 5 6 9 32 ?_
  decide +kernel

theorem step406300 : Forces 13 101 15 [1,4,11,0,2,8,13,7,12,14,6,3] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step353858 : Forces 13 101 14 [1,4,11,0,2,8,13,7,12,0,6,3] [] Required := by
  refine splitGap ?_ step406298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406299⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353859 : Forces 13 101 14 [1,4,11,0,2,8,0,7,12,13,6,3] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step263725 : Forces 13 101 13 [1,4,11,0,2,8,0,7,12,0,6,3] [] Required := by
  refine splitGap ?_ step353856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353857⟩, True.intro⟩, True.intro⟩, step353858⟩, True.intro⟩, True.intro⟩, step353859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353860 : Forces 13 101 14 [1,4,11,0,2,8,0,7,0,12,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step353861 : Forces 13 101 14 [1,4,11,13,2,8,0,7,0,12,6,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step353862 : Forces 13 101 14 [1,4,11,0,2,8,13,7,0,12,6,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step406301 : Forces 13 101 15 [1,4,11,0,2,8,0,7,13,12,6,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step406302 : Forces 13 101 15 [1,4,11,14,2,8,0,7,13,12,6,3] [] Required := by
  refine collision 1 5 8 11 31 ?_
  decide +kernel

theorem step406303 : Forces 13 101 15 [1,4,11,0,2,8,14,7,13,12,6,3] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step353863 : Forces 13 101 14 [1,4,11,0,2,8,0,7,13,12,6,3] [] Required := by
  refine splitGap ?_ step406301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406302⟩, True.intro⟩, True.intro⟩, step406303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263726 : Forces 13 101 13 [1,4,11,0,2,8,0,7,0,12,6,3] [] Required := by
  refine splitGap ?_ step353860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353861⟩, True.intro⟩, True.intro⟩, step353862⟩, True.intro⟩, step353863⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175692 : Forces 13 101 12 [1,4,11,0,2,8,0,7,0,0,6,3] [] Required := by
  refine splitGap ?_ step263722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263723⟩, True.intro⟩, True.intro⟩, step263724⟩, True.intro⟩, step263725⟩, step263726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175693 : Forces 13 101 12 [1,4,0,11,2,8,0,7,0,0,6,3] [] Required := by
  refine priced 9997 [(500,p 0x1964c4a0a92730939441c834618830c2),(333,p 0x1964c4a0990730839439c834618830c2),(1000,p 0x5c94a439ce)] ?_
  decide +kernel

theorem step263727 : Forces 13 101 13 [1,4,0,0,2,8,11,7,0,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step353864 : Forces 13 101 14 [1,4,12,0,2,8,11,7,0,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step353865 : Forces 13 101 14 [1,4,12,13,2,8,11,7,0,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c),(1,p 0x196494a04a4e),(1,p 0xca64a50)] ?_
  decide +kernel

theorem step406304 : Forces 13 101 15 [1,4,12,0,2,8,11,7,13,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step406305 : Forces 13 101 15 [1,4,12,14,2,8,11,7,13,0,6,3] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step406306 : Forces 13 101 15 [1,4,12,0,2,8,11,7,13,14,6,3] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step353866 : Forces 13 101 14 [1,4,12,0,2,8,11,7,13,0,6,3] [] Required := by
  refine splitGap ?_ step406304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353867 : Forces 13 101 14 [1,4,12,0,2,8,11,7,0,13,6,3] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step263728 : Forces 13 101 13 [1,4,12,0,2,8,11,7,0,0,6,3] [] Required := by
  refine splitGap ?_ step353864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353866⟩, step353867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263729 : Forces 13 101 13 [1,4,0,12,2,8,11,7,0,0,6,3] [] Required := by
  refine priced 9999 [(645,p 0x65931281693894984a4a34618830c2),(645,p 0xca64a501c318818c2),(323,p 0x6494a418c6)] ?_
  decide +kernel

theorem step263730 : Forces 13 101 13 [1,4,0,0,2,8,11,7,12,0,6,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step263731 : Forces 13 101 13 [1,4,0,0,2,8,11,7,0,12,6,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step175694 : Forces 13 101 12 [1,4,0,0,2,8,11,7,0,0,6,3] [] Required := by
  refine splitGap ?_ step263727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263728⟩, step263729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263730⟩, step263731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263732 : Forces 13 101 13 [1,4,0,0,2,8,0,7,11,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step353868 : Forces 13 101 14 [1,4,12,0,2,8,0,7,11,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step353869 : Forces 13 101 14 [1,4,12,13,2,8,0,7,11,0,6,3] [] Required := by
  refine priced 10 [(1,p 0x64c52462904c939841ca),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step406307 : Forces 13 101 15 [1,4,12,0,2,8,13,7,11,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step406308 : Forces 13 101 15 [1,4,12,14,2,8,13,7,11,0,6,3] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step406309 : Forces 13 101 15 [1,4,12,0,2,8,13,7,11,14,6,3] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step353870 : Forces 13 101 14 [1,4,12,0,2,8,13,7,11,0,6,3] [] Required := by
  refine splitGap ?_ step406307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406308⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406310 : Forces 13 101 15 [1,4,12,0,2,8,0,7,11,13,6,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step406311 : Forces 13 101 15 [1,4,12,14,2,8,0,7,11,13,6,3] [] Required := by
  refine collision 0 5 8 12 33 ?_
  decide +kernel

theorem step406312 : Forces 13 101 15 [1,4,12,0,2,8,14,7,11,13,6,3] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step353871 : Forces 13 101 14 [1,4,12,0,2,8,0,7,11,13,6,3] [] Required := by
  refine splitGap ?_ step406310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406311⟩, True.intro⟩, True.intro⟩, step406312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263733 : Forces 13 101 13 [1,4,12,0,2,8,0,7,11,0,6,3] [] Required := by
  refine splitGap ?_ step353868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353869⟩, True.intro⟩, True.intro⟩, step353870⟩, True.intro⟩, True.intro⟩, step353871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263734 : Forces 13 101 13 [1,4,0,12,2,8,0,7,11,0,6,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730939439c834518828c2)] ?_
  decide +kernel

theorem step353872 : Forces 13 101 14 [1,4,0,0,2,8,12,7,11,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step353873 : Forces 13 101 14 [1,4,13,0,2,8,12,7,11,0,6,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step353874 : Forces 13 101 14 [1,4,0,13,2,8,12,7,11,0,6,3] [] Required := by
  refine priced 10002 [(645,p 0xc98a48c520528e34618828c2),(323,p 0x64c52452902c518828c2),(1290,p 0x5294)] ?_
  decide +kernel

theorem step353875 : Forces 13 101 14 [1,4,0,0,2,8,12,7,11,13,6,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step263735 : Forces 13 101 13 [1,4,0,0,2,8,12,7,11,0,6,3] [] Required := by
  refine splitGap ?_ step353872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353873⟩, step353874⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263736 : Forces 13 101 13 [1,4,0,0,2,8,0,7,11,12,6,3] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step175695 : Forces 13 101 12 [1,4,0,0,2,8,0,7,11,0,6,3] [] Required := by
  refine splitGap ?_ step263732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263733⟩, step263734⟩, True.intro⟩, True.intro⟩, step263735⟩, True.intro⟩, True.intro⟩, step263736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263737 : Forces 13 101 13 [1,4,0,0,2,8,0,7,0,11,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step263738 : Forces 13 101 13 [1,4,12,0,2,8,0,7,0,11,6,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step263739 : Forces 13 101 13 [1,4,0,12,2,8,0,7,0,11,6,3] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step263740 : Forces 13 101 13 [1,4,0,0,2,8,12,7,0,11,6,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step353876 : Forces 13 101 14 [1,4,0,0,2,8,0,7,12,11,6,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step353877 : Forces 13 101 14 [1,4,13,0,2,8,0,7,12,11,6,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step353878 : Forces 13 101 14 [1,4,0,13,2,8,0,7,12,11,6,3] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step353879 : Forces 13 101 14 [1,4,0,0,2,8,13,7,12,11,6,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step263741 : Forces 13 101 13 [1,4,0,0,2,8,0,7,12,11,6,3] [] Required := by
  refine splitGap ?_ step353876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353877⟩, step353878⟩, True.intro⟩, True.intro⟩, step353879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175696 : Forces 13 101 12 [1,4,0,0,2,8,0,7,0,11,6,3] [] Required := by
  refine splitGap ?_ step263737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263738⟩, step263739⟩, True.intro⟩, True.intro⟩, step263740⟩, True.intro⟩, step263741⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109030 : Forces 13 101 11 [1,4,0,0,2,8,0,7,0,0,6,3] [] Required := by
  refine splitGap ?_ step175691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175692⟩, step175693⟩, True.intro⟩, True.intro⟩, step175694⟩, True.intro⟩, step175695⟩, step175696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56947 : Forces 13 101 10 [1,4,0,0,2,8,0,7,0,0,6,3] [] Required := by
  refine advance 4 6 ?_ step109030
  decide +kernel

theorem step25885 : Forces 13 101 9 [1,4,0,0,2,8,0,7,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step56947
  decide +kernel

theorem step109031 : Forces 13 101 11 [1,4,0,0,2,0,8,7,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step109032 : Forces 13 101 11 [1,4,10,0,2,0,8,7,0,0,6,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step175697 : Forces 13 101 12 [1,4,0,10,2,0,8,7,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step175698 : Forces 13 101 12 [1,4,11,10,2,0,8,7,0,0,6,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step175699 : Forces 13 101 12 [1,4,0,10,2,11,8,7,0,0,6,3] [] Required := by
  refine priced 10003 [(189,p 0x65931281693894984a4a3c618830c2),(377,p 0x65931281493894984a4a3c618830c2),(189,p 0x65931281493894984a4a34518828c2),(754,p 0x6494a418c6)] ?_
  decide +kernel

theorem step175700 : Forces 13 101 12 [1,4,0,10,2,0,8,7,11,0,6,3] [] Required := by
  refine priced 9997 [(357,p 0xc98a48c5205a8e4c9314418834518828c2),(179,p 0xc98a48c520528e44831439882c518828c2),(535,p 0x64c5245a9044831439882c518828c2)] ?_
  decide +kernel

theorem step353880 : Forces 13 101 14 [1,4,0,10,2,0,8,7,0,11,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step353881 : Forces 13 101 14 [1,4,13,10,2,0,8,7,0,11,6,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step353882 : Forces 13 101 14 [1,4,0,10,2,13,8,7,0,11,6,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step353883 : Forces 13 101 14 [1,4,0,10,2,0,8,7,13,11,6,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step263742 : Forces 13 101 13 [1,4,0,10,2,0,8,7,0,11,6,3] [] Required := by
  refine splitGap ?_ step353880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353881⟩, True.intro⟩, True.intro⟩, step353882⟩, True.intro⟩, True.intro⟩, step353883⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175701 : Forces 13 101 12 [1,4,0,10,2,0,8,7,0,11,6,3] [] Required := by
  refine advance 3 5 ?_ step263742
  decide +kernel

theorem step109033 : Forces 13 101 11 [1,4,0,10,2,0,8,7,0,0,6,3] [] Required := by
  refine splitGap ?_ step175697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175698⟩, True.intro⟩, True.intro⟩, step175699⟩, True.intro⟩, True.intro⟩, step175700⟩, step175701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175702 : Forces 13 101 12 [1,4,0,0,2,10,8,7,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step175703 : Forces 13 101 12 [1,4,11,0,2,10,8,7,0,0,6,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step175704 : Forces 13 101 12 [1,4,0,11,2,10,8,7,0,0,6,3] [] Required := by
  refine priced 10003 [(189,p 0x65931281693894984a4a3c618830c2),(377,p 0x65931281493894984a4a3c618830c2),(189,p 0x65931281493894984a4a34518828c2),(754,p 0x6494a418c6)] ?_
  decide +kernel

theorem step175705 : Forces 13 101 12 [1,4,0,0,2,10,8,7,11,0,6,3] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step175706 : Forces 13 101 12 [1,4,0,0,2,10,8,7,0,11,6,3] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step109034 : Forces 13 101 11 [1,4,0,0,2,10,8,7,0,0,6,3] [] Required := by
  refine splitGap ?_ step175702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175703⟩, step175704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175705⟩, step175706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175707 : Forces 13 101 12 [1,4,0,0,2,0,8,7,10,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step175708 : Forces 13 101 12 [1,4,11,0,2,0,8,7,10,0,6,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step175709 : Forces 13 101 12 [1,4,0,11,2,0,8,7,10,0,6,3] [] Required := by
  refine priced 9997 [(357,p 0xc98a48c5205a8e4c9314418834518828c2),(179,p 0xc98a48c520528e44831439882c518828c2),(535,p 0x64c5245a9044831439882c518828c2)] ?_
  decide +kernel

theorem step263743 : Forces 13 101 13 [1,4,0,0,2,11,8,7,10,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step263744 : Forces 13 101 13 [1,4,12,0,2,11,8,7,10,0,6,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step263745 : Forces 13 101 13 [1,4,0,12,2,11,8,7,10,0,6,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step263746 : Forces 13 101 13 [1,4,0,0,2,11,8,7,10,12,6,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step175710 : Forces 13 101 12 [1,4,0,0,2,11,8,7,10,0,6,3] [] Required := by
  refine splitGap ?_ step263743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263744⟩, step263745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175711 : Forces 13 101 12 [1,4,0,0,2,0,8,7,10,11,6,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step109035 : Forces 13 101 11 [1,4,0,0,2,0,8,7,10,0,6,3] [] Required := by
  refine splitGap ?_ step175707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175708⟩, step175709⟩, True.intro⟩, step175710⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175712 : Forces 13 101 12 [1,4,0,0,2,0,8,7,0,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step175713 : Forces 13 101 12 [1,4,11,0,2,0,8,7,0,10,6,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step263747 : Forces 13 101 13 [1,4,0,11,2,0,8,7,0,10,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step263748 : Forces 13 101 13 [1,4,12,11,2,0,8,7,0,10,6,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step449336 : Forces 13 101 18 [1,4,0,11,2,12,8,7,0,10,6,3] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449337 : Forces 13 101 18 [1,4,17,11,2,12,8,7,0,10,6,3] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step449338 : Forces 13 101 18 [1,4,0,11,2,12,8,7,17,10,6,3] [] Required := by
  refine collision 3 7 8 11 33 ?_
  decide +kernel

theorem step444852 : Forces 13 101 17 [1,4,0,11,2,12,8,7,0,10,6,3] [] Required := by
  refine splitGap ?_ step449336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449338⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step433127 : Forces 13 101 16 [1,4,0,11,2,12,8,7,0,10,6,3] [] Required := by
  refine advance 9 11 ?_ step444852
  decide +kernel

theorem step406313 : Forces 13 101 15 [1,4,0,11,2,12,8,7,0,10,6,3] [] Required := by
  refine advance 6 8 ?_ step433127
  decide +kernel

theorem step353884 : Forces 13 101 14 [1,4,0,11,2,12,8,7,0,10,6,3] [] Required := by
  refine advance 4 6 ?_ step406313
  decide +kernel

theorem step263749 : Forces 13 101 13 [1,4,0,11,2,12,8,7,0,10,6,3] [] Required := by
  refine advance 3 5 ?_ step353884
  decide +kernel

theorem step263750 : Forces 13 101 13 [1,4,0,11,2,0,8,7,12,10,6,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step175714 : Forces 13 101 12 [1,4,0,11,2,0,8,7,0,10,6,3] [] Required := by
  refine splitGap ?_ step263747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263748⟩, True.intro⟩, True.intro⟩, step263749⟩, True.intro⟩, True.intro⟩, step263750⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175715 : Forces 13 101 12 [1,4,0,0,2,11,8,7,0,10,6,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step263751 : Forces 13 101 13 [1,4,0,0,2,0,8,7,11,10,6,3] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step263752 : Forces 13 101 13 [1,4,12,0,2,0,8,7,11,10,6,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step263753 : Forces 13 101 13 [1,4,0,12,2,0,8,7,11,10,6,3] [] Required := by
  refine priced 9997 [(241,p 0x4c8314418834518828c2),(602,p 0x44831441882c518828c2),(241,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step263754 : Forces 13 101 13 [1,4,0,0,2,12,8,7,11,10,6,3] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step175716 : Forces 13 101 12 [1,4,0,0,2,0,8,7,11,10,6,3] [] Required := by
  refine splitGap ?_ step263751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263752⟩, step263753⟩, True.intro⟩, step263754⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109036 : Forces 13 101 11 [1,4,0,0,2,0,8,7,0,10,6,3] [] Required := by
  refine splitGap ?_ step175712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175713⟩, step175714⟩, True.intro⟩, step175715⟩, True.intro⟩, True.intro⟩, step175716⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56948 : Forces 13 101 10 [1,4,0,0,2,0,8,7,0,0,6,3] [] Required := by
  refine splitGap ?_ step109031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109032⟩, step109033⟩, True.intro⟩, step109034⟩, True.intro⟩, True.intro⟩, step109035⟩, step109036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25886 : Forces 13 101 9 [1,4,0,0,2,0,8,7,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step56948
  decide +kernel

theorem step109037 : Forces 13 101 11 [1,4,0,0,2,0,0,7,8,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step109038 : Forces 13 101 11 [1,4,10,0,2,0,0,7,8,0,6,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step109039 : Forces 13 101 11 [1,4,0,10,2,0,0,7,8,0,6,3] [] Required := by
  refine priced 4999 [(345,p 0x19314918a4154c8314418834518828c2),(172,p 0x19314918a41344731439882c518828c2)] ?_
  decide +kernel

theorem step175717 : Forces 13 101 12 [1,4,0,0,2,10,0,7,8,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step175718 : Forces 13 101 12 [1,4,11,0,2,10,0,7,8,0,6,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step175719 : Forces 13 101 12 [1,4,0,11,2,10,0,7,8,0,6,3] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c834518828c2),(527,p 0x64c52462904c939841ca2c518828c2)] ?_
  decide +kernel

theorem step353885 : Forces 13 101 14 [1,4,0,0,2,10,11,7,8,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step353886 : Forces 13 101 14 [1,4,13,0,2,10,11,7,8,0,6,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step353887 : Forces 13 101 14 [1,4,0,13,2,10,11,7,8,0,6,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step353888 : Forces 13 101 14 [1,4,0,0,2,10,11,7,8,13,6,3] [] Required := by
  refine collision 4 8 8 12 30 ?_
  decide +kernel

theorem step263755 : Forces 13 101 13 [1,4,0,0,2,10,11,7,8,0,6,3] [] Required := by
  refine splitGap ?_ step353885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353886⟩, step353887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175720 : Forces 13 101 12 [1,4,0,0,2,10,11,7,8,0,6,3] [] Required := by
  refine advance 4 6 ?_ step263755
  decide +kernel

theorem step353889 : Forces 13 101 14 [1,4,0,0,2,10,0,7,8,11,6,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step353890 : Forces 13 101 14 [1,4,13,0,2,10,0,7,8,11,6,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step353891 : Forces 13 101 14 [1,4,0,13,2,10,0,7,8,11,6,3] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step353892 : Forces 13 101 14 [1,4,0,0,2,10,13,7,8,11,6,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step263756 : Forces 13 101 13 [1,4,0,0,2,10,0,7,8,11,6,3] [] Required := by
  refine splitGap ?_ step353889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353890⟩, step353891⟩, True.intro⟩, True.intro⟩, step353892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175721 : Forces 13 101 12 [1,4,0,0,2,10,0,7,8,11,6,3] [] Required := by
  refine advance 4 6 ?_ step263756
  decide +kernel

theorem step109040 : Forces 13 101 11 [1,4,0,0,2,10,0,7,8,0,6,3] [] Required := by
  refine splitGap ?_ step175717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175718⟩, step175719⟩, True.intro⟩, True.intro⟩, step175720⟩, True.intro⟩, True.intro⟩, step175721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175722 : Forces 13 101 12 [1,4,0,0,2,0,10,7,8,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step175723 : Forces 13 101 12 [1,4,11,0,2,0,10,7,8,0,6,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step175724 : Forces 13 101 12 [1,4,0,11,2,0,10,7,8,0,6,3] [] Required := by
  refine priced 9997 [(357,p 0xc98a48c5205a8e4c9314418834518828c2),(179,p 0xc98a48c520528e44831439882c518828c2),(535,p 0x64c5245a9044831439882c518828c2)] ?_
  decide +kernel

theorem step263757 : Forces 13 101 13 [1,4,0,0,2,11,10,7,8,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step263758 : Forces 13 101 13 [1,4,12,0,2,11,10,7,8,0,6,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step263759 : Forces 13 101 13 [1,4,0,12,2,11,10,7,8,0,6,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step263760 : Forces 13 101 13 [1,4,0,0,2,11,10,7,8,12,6,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step175725 : Forces 13 101 12 [1,4,0,0,2,11,10,7,8,0,6,3] [] Required := by
  refine splitGap ?_ step263757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263758⟩, step263759⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175726 : Forces 13 101 12 [1,4,0,0,2,0,10,7,8,11,6,3] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step109041 : Forces 13 101 11 [1,4,0,0,2,0,10,7,8,0,6,3] [] Required := by
  refine splitGap ?_ step175722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175723⟩, step175724⟩, True.intro⟩, step175725⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175727 : Forces 13 101 12 [1,4,0,0,2,0,0,7,8,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step175728 : Forces 13 101 12 [1,4,11,0,2,0,0,7,8,10,6,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step175729 : Forces 13 101 12 [1,4,0,11,2,0,0,7,8,10,6,3] [] Required := by
  refine priced 9999 [(833,p 0x154c831439882c518828c2),(278,p 0x1344731431882c518828c2)] ?_
  decide +kernel

theorem step263761 : Forces 13 101 13 [1,4,0,0,2,11,0,7,8,10,6,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step263762 : Forces 13 101 13 [1,4,12,0,2,11,0,7,8,10,6,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step263763 : Forces 13 101 13 [1,4,0,12,2,11,0,7,8,10,6,3] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step263764 : Forces 13 101 13 [1,4,0,0,2,11,12,7,8,10,6,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step175730 : Forces 13 101 12 [1,4,0,0,2,11,0,7,8,10,6,3] [] Required := by
  refine splitGap ?_ step263761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263762⟩, step263763⟩, True.intro⟩, True.intro⟩, step263764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175731 : Forces 13 101 12 [1,4,0,0,2,0,11,7,8,10,6,3] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step109042 : Forces 13 101 11 [1,4,0,0,2,0,0,7,8,10,6,3] [] Required := by
  refine splitGap ?_ step175727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175728⟩, step175729⟩, True.intro⟩, step175730⟩, step175731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56949 : Forces 13 101 10 [1,4,0,0,2,0,0,7,8,0,6,3] [] Required := by
  refine splitGap ?_ step109037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109038⟩, step109039⟩, True.intro⟩, step109040⟩, step109041⟩, True.intro⟩, True.intro⟩, step109042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25887 : Forces 13 101 9 [1,4,0,0,2,0,0,7,8,0,6,3] [] Required := by
  refine advance 10 12 ?_ step56949
  decide +kernel

theorem step109043 : Forces 13 101 11 [1,4,0,0,2,0,0,7,0,8,6,3] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step109044 : Forces 13 101 11 [1,4,10,0,2,0,0,7,0,8,6,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step175732 : Forces 13 101 12 [1,4,0,10,2,0,0,7,0,8,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step175733 : Forces 13 101 12 [1,4,11,10,2,0,0,7,0,8,6,3] [] Required := by
  refine priced 10000 [(294,p 0x1931282a99262873103186),(294,p 0xc9694134483143988),(294,p 0xc9694134483143188),(589,p 0x5494a089e398a)] ?_
  decide +kernel

theorem step175734 : Forces 13 101 12 [1,4,0,10,2,11,0,7,0,8,6,3] [] Required := by
  refine priced 1 [(1,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step353893 : Forces 13 101 14 [1,4,0,10,2,0,11,7,0,8,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step353894 : Forces 13 101 14 [1,4,13,10,2,0,11,7,0,8,6,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step444853 : Forces 13 101 17 [1,4,0,10,2,13,11,7,0,8,6,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444854 : Forces 13 101 17 [1,4,16,10,2,13,11,7,0,8,6,3] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step444855 : Forces 13 101 17 [1,4,0,10,2,13,11,7,16,8,6,3] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step433128 : Forces 13 101 16 [1,4,0,10,2,13,11,7,0,8,6,3] [] Required := by
  refine splitGap ?_ step444853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406314 : Forces 13 101 15 [1,4,0,10,2,13,11,7,0,8,6,3] [] Required := by
  refine advance 4 6 ?_ step433128
  decide +kernel

theorem step353895 : Forces 13 101 14 [1,4,0,10,2,13,11,7,0,8,6,3] [] Required := by
  refine advance 9 11 ?_ step406314
  decide +kernel

theorem step353896 : Forces 13 101 14 [1,4,0,10,2,0,11,7,13,8,6,3] [] Required := by
  refine priced 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] ?_
  decide +kernel

theorem step263765 : Forces 13 101 13 [1,4,0,10,2,0,11,7,0,8,6,3] [] Required := by
  refine splitGap ?_ step353893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353894⟩, True.intro⟩, True.intro⟩, step353895⟩, True.intro⟩, True.intro⟩, step353896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175735 : Forces 13 101 12 [1,4,0,10,2,0,11,7,0,8,6,3] [] Required := by
  refine advance 3 5 ?_ step263765
  decide +kernel

theorem step175736 : Forces 13 101 12 [1,4,0,10,2,0,0,7,11,8,6,3] [] Required := by
  refine priced 9 [(1,p 0x1344831439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step109045 : Forces 13 101 11 [1,4,0,10,2,0,0,7,0,8,6,3] [] Required := by
  refine splitGap ?_ step175732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175733⟩, True.intro⟩, True.intro⟩, step175734⟩, step175735⟩, True.intro⟩, step175736⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175737 : Forces 13 101 12 [1,4,0,0,2,10,0,7,0,8,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step175738 : Forces 13 101 12 [1,4,11,0,2,10,0,7,0,8,6,3] [] Required := by
  refine priced 2 [(1,p 0x12948739c2908),(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step175739 : Forces 13 101 12 [1,4,0,11,2,10,0,7,0,8,6,3] [] Required := by
  refine priced 1 [(1,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step353897 : Forces 13 101 14 [1,4,0,0,2,10,11,7,0,8,6,3] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step353898 : Forces 13 101 14 [1,4,13,0,2,10,11,7,0,8,6,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step444856 : Forces 13 101 17 [1,4,0,13,2,10,11,7,0,8,6,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444857 : Forces 13 101 17 [1,4,16,13,2,10,11,7,0,8,6,3] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step444858 : Forces 13 101 17 [1,4,0,13,2,10,11,7,16,8,6,3] [] Required := by
  refine collision 4 8 8 11 30 ?_
  decide +kernel

theorem step433129 : Forces 13 101 16 [1,4,0,13,2,10,11,7,0,8,6,3] [] Required := by
  refine splitGap ?_ step444856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444857⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444858⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406315 : Forces 13 101 15 [1,4,0,13,2,10,11,7,0,8,6,3] [] Required := by
  refine advance 3 5 ?_ step433129
  decide +kernel

theorem step353899 : Forces 13 101 14 [1,4,0,13,2,10,11,7,0,8,6,3] [] Required := by
  refine advance 9 11 ?_ step406315
  decide +kernel

theorem step353900 : Forces 13 101 14 [1,4,0,0,2,10,11,7,13,8,6,3] [] Required := by
  refine collision 4 8 8 12 30 ?_
  decide +kernel

theorem step263766 : Forces 13 101 13 [1,4,0,0,2,10,11,7,0,8,6,3] [] Required := by
  refine splitGap ?_ step353897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353898⟩, step353899⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175740 : Forces 13 101 12 [1,4,0,0,2,10,11,7,0,8,6,3] [] Required := by
  refine advance 4 6 ?_ step263766
  decide +kernel

theorem step353901 : Forces 13 101 14 [1,4,0,0,2,10,0,7,11,8,6,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step353902 : Forces 13 101 14 [1,4,13,0,2,10,0,7,11,8,6,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step353903 : Forces 13 101 14 [1,4,0,13,2,10,0,7,11,8,6,3] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step353904 : Forces 13 101 14 [1,4,0,0,2,10,13,7,11,8,6,3] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step263767 : Forces 13 101 13 [1,4,0,0,2,10,0,7,11,8,6,3] [] Required := by
  refine splitGap ?_ step353901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353902⟩, step353903⟩, True.intro⟩, True.intro⟩, step353904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175741 : Forces 13 101 12 [1,4,0,0,2,10,0,7,11,8,6,3] [] Required := by
  refine advance 4 6 ?_ step263767
  decide +kernel

theorem step109046 : Forces 13 101 11 [1,4,0,0,2,10,0,7,0,8,6,3] [] Required := by
  refine splitGap ?_ step175737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175738⟩, step175739⟩, True.intro⟩, True.intro⟩, step175740⟩, True.intro⟩, step175741⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109047 : Forces 13 101 11 [1,4,0,0,2,0,10,7,0,8,6,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step109048 : Forces 13 101 11 [1,4,0,0,2,0,0,7,10,8,6,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step56950 : Forces 13 101 10 [1,4,0,0,2,0,0,7,0,8,6,3] [] Required := by
  refine splitGap ?_ step109043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109044⟩, step109045⟩, True.intro⟩, step109046⟩, step109047⟩, True.intro⟩, step109048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25888 : Forces 13 101 9 [1,4,0,0,2,0,0,7,0,8,6,3] [] Required := by
  refine advance 10 12 ?_ step56950
  decide +kernel

theorem step11710 : Forces 13 101 8 [1,4,0,0,2,0,0,7,0,0,6,3] [] Required := by
  refine splitGap ?_ step25882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25883⟩, step25884⟩, True.intro⟩, step25885⟩, step25886⟩, True.intro⟩, step25887⟩, step25888⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
