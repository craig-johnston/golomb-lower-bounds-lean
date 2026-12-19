import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step72530 : Forces 13 101 10 [1,3,0,0,6,0,0,0,8,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step131620 : Forces 13 101 11 [1,3,9,0,6,0,0,0,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step131621 : Forces 13 101 11 [1,3,9,10,6,0,0,0,8,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step131622 : Forces 13 101 11 [1,3,9,0,6,10,0,0,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x529444739c2108)] ?_
  decide +kernel

theorem step206843 : Forces 13 101 12 [1,3,9,0,6,0,10,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step206844 : Forces 13 101 12 [1,3,9,11,6,0,10,0,8,0,5,2] [] Required := by
  refine priced 10003 [(1429,p 0x1931492a4a0e4473143188),(1428,p 0x8420318c)] ?_
  decide +kernel

theorem step416852 : Forces 13 101 15 [1,3,9,0,6,11,10,0,8,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step416853 : Forces 13 101 15 [1,3,9,14,6,11,10,0,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step437651 : Forces 13 101 16 [1,3,9,0,6,11,10,14,8,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437652 : Forces 13 101 16 [1,3,9,15,6,11,10,14,8,0,5,2] [] Required := by
  refine collision 3 6 6 9 32 ?_
  decide +kernel

theorem step437653 : Forces 13 101 16 [1,3,9,0,6,11,10,14,8,15,5,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step416854 : Forces 13 101 15 [1,3,9,0,6,11,10,14,8,0,5,2] [] Required := by
  refine splitGap ?_ step437651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416855 : Forces 13 101 15 [1,3,9,0,6,11,10,0,8,14,5,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step374740 : Forces 13 101 14 [1,3,9,0,6,11,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step416852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416853⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416854⟩, True.intro⟩, step416855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298351 : Forces 13 101 13 [1,3,9,0,6,11,10,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step374740
  decide +kernel

theorem step206845 : Forces 13 101 12 [1,3,9,0,6,11,10,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step298351
  decide +kernel

theorem step416856 : Forces 13 101 15 [1,3,9,0,6,0,10,11,8,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step416857 : Forces 13 101 15 [1,3,9,14,6,0,10,11,8,0,5,2] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step437654 : Forces 13 101 16 [1,3,9,0,6,14,10,11,8,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437655 : Forces 13 101 16 [1,3,9,15,6,14,10,11,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step437656 : Forces 13 101 16 [1,3,9,0,6,14,10,11,8,15,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step416858 : Forces 13 101 15 [1,3,9,0,6,14,10,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step437654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416859 : Forces 13 101 15 [1,3,9,0,6,0,10,11,8,14,5,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step374741 : Forces 13 101 14 [1,3,9,0,6,0,10,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step416856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416857⟩, True.intro⟩, step416858⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298352 : Forces 13 101 13 [1,3,9,0,6,0,10,11,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step374741
  decide +kernel

theorem step206846 : Forces 13 101 12 [1,3,9,0,6,0,10,11,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step298352
  decide +kernel

theorem step206847 : Forces 13 101 12 [1,3,9,0,6,0,10,0,8,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x1084063182108)] ?_
  decide +kernel

theorem step131623 : Forces 13 101 11 [1,3,9,0,6,0,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step206843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step206844⟩, True.intro⟩, step206845⟩, True.intro⟩, step206846⟩, True.intro⟩, step206847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206848 : Forces 13 101 12 [1,3,9,0,6,0,0,10,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step206849 : Forces 13 101 12 [1,3,9,11,6,0,0,10,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134473143188),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step416860 : Forces 13 101 15 [1,3,9,0,6,11,0,10,8,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step437657 : Forces 13 101 16 [1,3,9,14,6,11,0,10,8,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step437658 : Forces 13 101 16 [1,3,9,14,6,11,15,10,8,0,5,2] [] Required := by
  refine collision 0 5 6 9 33 ?_
  decide +kernel

theorem step437659 : Forces 13 101 16 [1,3,9,14,6,11,0,10,8,15,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step416861 : Forces 13 101 15 [1,3,9,14,6,11,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step437657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437658⟩, True.intro⟩, True.intro⟩, step437659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437660 : Forces 13 101 16 [1,3,9,0,6,11,14,10,8,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437661 : Forces 13 101 16 [1,3,9,15,6,11,14,10,8,0,5,2] [] Required := by
  refine collision 3 6 6 9 32 ?_
  decide +kernel

theorem step446220 : Forces 13 101 17 [1,3,9,0,6,11,14,10,8,15,5,2] [16] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step446221 : Forces 13 101 17 [1,3,9,16,6,11,14,10,8,15,5,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step437662 : Forces 13 101 16 [1,3,9,0,6,11,14,10,8,15,5,2] [] Required := by
  refine splitGap ?_ step446220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446221⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416862 : Forces 13 101 15 [1,3,9,0,6,11,14,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step437660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437663 : Forces 13 101 16 [1,3,9,0,6,11,0,10,8,14,5,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step437664 : Forces 13 101 16 [1,3,9,15,6,11,0,10,8,14,5,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step437665 : Forces 13 101 16 [1,3,9,0,6,11,15,10,8,14,5,2] [] Required := by
  refine collision 4 7 7 10 32 ?_
  decide +kernel

theorem step416863 : Forces 13 101 15 [1,3,9,0,6,11,0,10,8,14,5,2] [] Required := by
  refine splitGap ?_ step437663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437664⟩, True.intro⟩, True.intro⟩, step437665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374742 : Forces 13 101 14 [1,3,9,0,6,11,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step416860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416861⟩, True.intro⟩, True.intro⟩, step416862⟩, True.intro⟩, True.intro⟩, step416863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298353 : Forces 13 101 13 [1,3,9,0,6,11,0,10,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step374742
  decide +kernel

theorem step206850 : Forces 13 101 12 [1,3,9,0,6,11,0,10,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step298353
  decide +kernel

theorem step416864 : Forces 13 101 15 [1,3,9,0,6,0,11,10,8,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step416865 : Forces 13 101 15 [1,3,9,14,6,0,11,10,8,0,5,2] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step437666 : Forces 13 101 16 [1,3,9,0,6,14,11,10,8,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437667 : Forces 13 101 16 [1,3,9,15,6,14,11,10,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step437668 : Forces 13 101 16 [1,3,9,0,6,14,11,10,8,15,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step416866 : Forces 13 101 15 [1,3,9,0,6,14,11,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step437666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416867 : Forces 13 101 15 [1,3,9,0,6,0,11,10,8,14,5,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step374743 : Forces 13 101 14 [1,3,9,0,6,0,11,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step416864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416865⟩, True.intro⟩, step416866⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298354 : Forces 13 101 13 [1,3,9,0,6,0,11,10,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step374743
  decide +kernel

theorem step206851 : Forces 13 101 12 [1,3,9,0,6,0,11,10,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step298354
  decide +kernel

theorem step206852 : Forces 13 101 12 [1,3,9,0,6,0,0,10,8,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step131624 : Forces 13 101 11 [1,3,9,0,6,0,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step206848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step206849⟩, True.intro⟩, step206850⟩, step206851⟩, True.intro⟩, True.intro⟩, step206852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131625 : Forces 13 101 11 [1,3,9,0,6,0,0,0,8,10,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x4cf3463142908),(3334,p 0x113c63182108)] ?_
  decide +kernel

theorem step72531 : Forces 13 101 10 [1,3,9,0,6,0,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step131620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131621⟩, True.intro⟩, step131622⟩, step131623⟩, step131624⟩, True.intro⟩, step131625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131626 : Forces 13 101 11 [1,3,0,9,6,0,0,0,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step131627 : Forces 13 101 11 [1,3,10,9,6,0,0,0,8,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step206853 : Forces 13 101 12 [1,3,0,9,6,10,0,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step206854 : Forces 13 101 12 [1,3,11,9,6,10,0,0,8,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step298355 : Forces 13 101 13 [1,3,0,9,6,10,11,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step298356 : Forces 13 101 13 [1,3,12,9,6,10,11,0,8,0,5,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step374744 : Forces 13 101 14 [1,3,0,9,6,10,11,12,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374745 : Forces 13 101 14 [1,3,13,9,6,10,11,12,8,0,5,2] [] Required := by
  refine collision 1 5 6 9 31 ?_
  decide +kernel

theorem step374746 : Forces 13 101 14 [1,3,0,9,6,10,11,12,8,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step298357 : Forces 13 101 13 [1,3,0,9,6,10,11,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step374744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298358 : Forces 13 101 13 [1,3,0,9,6,10,11,0,8,12,5,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step206855 : Forces 13 101 12 [1,3,0,9,6,10,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step298355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298357⟩, True.intro⟩, step298358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298359 : Forces 13 101 13 [1,3,0,9,6,10,0,11,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step298360 : Forces 13 101 13 [1,3,12,9,6,10,0,11,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step374747 : Forces 13 101 14 [1,3,0,9,6,10,12,11,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374748 : Forces 13 101 14 [1,3,13,9,6,10,12,11,8,0,5,2] [] Required := by
  refine collision 1 5 6 9 31 ?_
  decide +kernel

theorem step374749 : Forces 13 101 14 [1,3,0,9,6,10,12,11,8,13,5,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step298361 : Forces 13 101 13 [1,3,0,9,6,10,12,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step374747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298362 : Forces 13 101 13 [1,3,0,9,6,10,0,11,8,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step206856 : Forces 13 101 12 [1,3,0,9,6,10,0,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step298359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298360⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298361⟩, True.intro⟩, True.intro⟩, step298362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206857 : Forces 13 101 12 [1,3,0,9,6,10,0,0,8,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step131628 : Forces 13 101 11 [1,3,0,9,6,10,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step206853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206854⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206855⟩, step206856⟩, True.intro⟩, step206857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206858 : Forces 13 101 12 [1,3,0,9,6,0,10,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step206859 : Forces 13 101 12 [1,3,11,9,6,0,10,0,8,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step298363 : Forces 13 101 13 [1,3,0,9,6,11,10,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step298364 : Forces 13 101 13 [1,3,12,9,6,11,10,0,8,0,5,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step374750 : Forces 13 101 14 [1,3,0,9,6,11,10,12,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374751 : Forces 13 101 14 [1,3,13,9,6,11,10,12,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step374752 : Forces 13 101 14 [1,3,0,9,6,11,10,12,8,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step298365 : Forces 13 101 13 [1,3,0,9,6,11,10,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step374750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298366 : Forces 13 101 13 [1,3,0,9,6,11,10,0,8,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step206860 : Forces 13 101 12 [1,3,0,9,6,11,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step298363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298365⟩, True.intro⟩, step298366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298367 : Forces 13 101 13 [1,3,0,9,6,0,10,11,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step298368 : Forces 13 101 13 [1,3,12,9,6,0,10,11,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step374753 : Forces 13 101 14 [1,3,0,9,6,12,10,11,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374754 : Forces 13 101 14 [1,3,13,9,6,12,10,11,8,0,5,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step374755 : Forces 13 101 14 [1,3,0,9,6,12,10,11,8,13,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step298369 : Forces 13 101 13 [1,3,0,9,6,12,10,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step374753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374754⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298370 : Forces 13 101 13 [1,3,0,9,6,0,10,11,8,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step206861 : Forces 13 101 12 [1,3,0,9,6,0,10,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step298367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298368⟩, True.intro⟩, True.intro⟩, step298369⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298371 : Forces 13 101 13 [1,3,0,9,6,0,10,0,8,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step298372 : Forces 13 101 13 [1,3,12,9,6,0,10,0,8,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step298373 : Forces 13 101 13 [1,3,0,9,6,12,10,0,8,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step374756 : Forces 13 101 14 [1,3,0,9,6,0,10,12,8,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step374757 : Forces 13 101 14 [1,3,13,9,6,0,10,12,8,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step374758 : Forces 13 101 14 [1,3,0,9,6,13,10,12,8,11,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step298374 : Forces 13 101 13 [1,3,0,9,6,0,10,12,8,11,5,2] [] Required := by
  refine splitGap ?_ step374756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374757⟩, True.intro⟩, True.intro⟩, step374758⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206862 : Forces 13 101 12 [1,3,0,9,6,0,10,0,8,11,5,2] [] Required := by
  refine splitGap ?_ step298371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298372⟩, True.intro⟩, True.intro⟩, step298373⟩, True.intro⟩, step298374⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131629 : Forces 13 101 11 [1,3,0,9,6,0,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step206858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206859⟩, True.intro⟩, True.intro⟩, step206860⟩, True.intro⟩, step206861⟩, True.intro⟩, step206862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206863 : Forces 13 101 12 [1,3,0,9,6,0,0,10,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step206864 : Forces 13 101 12 [1,3,11,9,6,0,0,10,8,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step298375 : Forces 13 101 13 [1,3,0,9,6,11,0,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step298376 : Forces 13 101 13 [1,3,12,9,6,11,0,10,8,0,5,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step374759 : Forces 13 101 14 [1,3,0,9,6,11,12,10,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374760 : Forces 13 101 14 [1,3,13,9,6,11,12,10,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step374761 : Forces 13 101 14 [1,3,0,9,6,11,12,10,8,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step298377 : Forces 13 101 13 [1,3,0,9,6,11,12,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step374759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298378 : Forces 13 101 13 [1,3,0,9,6,11,0,10,8,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step206865 : Forces 13 101 12 [1,3,0,9,6,11,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step298375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298376⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298377⟩, True.intro⟩, True.intro⟩, step298378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298379 : Forces 13 101 13 [1,3,0,9,6,0,11,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step298380 : Forces 13 101 13 [1,3,12,9,6,0,11,10,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step298381 : Forces 13 101 13 [1,3,0,9,6,12,11,10,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step374762 : Forces 13 101 14 [1,3,0,9,6,0,11,10,8,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step374763 : Forces 13 101 14 [1,3,13,9,6,0,11,10,8,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step374764 : Forces 13 101 14 [1,3,0,9,6,13,11,10,8,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step298382 : Forces 13 101 13 [1,3,0,9,6,0,11,10,8,12,5,2] [] Required := by
  refine splitGap ?_ step374762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374763⟩, True.intro⟩, True.intro⟩, step374764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206866 : Forces 13 101 12 [1,3,0,9,6,0,11,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step298379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298380⟩, True.intro⟩, True.intro⟩, step298381⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206867 : Forces 13 101 12 [1,3,0,9,6,0,0,10,8,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step131630 : Forces 13 101 11 [1,3,0,9,6,0,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step206863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206864⟩, True.intro⟩, True.intro⟩, step206865⟩, step206866⟩, True.intro⟩, True.intro⟩, step206867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131631 : Forces 13 101 11 [1,3,0,9,6,0,0,0,8,10,5,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step72532 : Forces 13 101 10 [1,3,0,9,6,0,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step131626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131627⟩, True.intro⟩, True.intro⟩, step131628⟩, step131629⟩, step131630⟩, True.intro⟩, step131631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131632 : Forces 13 101 11 [1,3,0,0,6,9,0,0,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step206868 : Forces 13 101 12 [1,3,10,0,6,9,0,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step206869 : Forces 13 101 12 [1,3,10,11,6,9,0,0,8,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x19314932992730739439c8),(1,p 0x1931492a992730739439c8)] ?_
  decide +kernel

theorem step298383 : Forces 13 101 13 [1,3,10,0,6,9,11,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step298384 : Forces 13 101 13 [1,3,10,12,6,9,11,0,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step298385 : Forces 13 101 13 [1,3,10,0,6,9,11,12,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step298386 : Forces 13 101 13 [1,3,10,0,6,9,11,0,8,12,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step206870 : Forces 13 101 12 [1,3,10,0,6,9,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step298383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step298384⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298385⟩, True.intro⟩, step298386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298387 : Forces 13 101 13 [1,3,10,0,6,9,0,11,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step446222 : Forces 13 101 17 [1,3,10,12,6,9,0,11,8,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step446223 : Forces 13 101 17 [1,3,10,12,6,9,16,11,8,0,5,2] [] Required := by
  refine collision 3 6 6 8 27 ?_
  decide +kernel

theorem step446224 : Forces 13 101 17 [1,3,10,12,6,9,0,11,8,16,5,2] [] Required := by
  refine collision 1 5 8 12 31 ?_
  decide +kernel

theorem step437669 : Forces 13 101 16 [1,3,10,12,6,9,0,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step446222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446223⟩, True.intro⟩, True.intro⟩, step446224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416868 : Forces 13 101 15 [1,3,10,12,6,9,0,11,8,0,5,2] [] Required := by
  refine advance 4 6 ?_ step437669
  decide +kernel

theorem step374765 : Forces 13 101 14 [1,3,10,12,6,9,0,11,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step416868
  decide +kernel

theorem step298388 : Forces 13 101 13 [1,3,10,12,6,9,0,11,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step374765
  decide +kernel

theorem step446225 : Forces 13 101 17 [1,3,10,0,6,9,12,11,8,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446226 : Forces 13 101 17 [1,3,10,16,6,9,12,11,8,0,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step446227 : Forces 13 101 17 [1,3,10,0,6,9,12,11,8,16,5,2] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step437670 : Forces 13 101 16 [1,3,10,0,6,9,12,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step446225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416869 : Forces 13 101 15 [1,3,10,0,6,9,12,11,8,0,5,2] [] Required := by
  refine advance 4 6 ?_ step437670
  decide +kernel

theorem step374766 : Forces 13 101 14 [1,3,10,0,6,9,12,11,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step416869
  decide +kernel

theorem step298389 : Forces 13 101 13 [1,3,10,0,6,9,12,11,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step374766
  decide +kernel

theorem step298390 : Forces 13 101 13 [1,3,10,0,6,9,0,11,8,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step206871 : Forces 13 101 12 [1,3,10,0,6,9,0,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step298387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step298388⟩, True.intro⟩, True.intro⟩, step298389⟩, True.intro⟩, True.intro⟩, step298390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206872 : Forces 13 101 12 [1,3,10,0,6,9,0,0,8,11,5,2] [] Required := by
  refine priced 9998 [(833,p 0x2a990730739468a41852082902),(2500,p 0x44739c2108),(2500,p 0x2239ce)] ?_
  decide +kernel

theorem step131633 : Forces 13 101 11 [1,3,10,0,6,9,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step206868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step206869⟩, True.intro⟩, True.intro⟩, step206870⟩, step206871⟩, True.intro⟩, step206872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206873 : Forces 13 101 12 [1,3,0,10,6,9,0,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step206874 : Forces 13 101 12 [1,3,11,10,6,9,0,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step298391 : Forces 13 101 13 [1,3,0,10,6,9,11,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step298392 : Forces 13 101 13 [1,3,12,10,6,9,11,0,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step298393 : Forces 13 101 13 [1,3,0,10,6,9,11,12,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step298394 : Forces 13 101 13 [1,3,0,10,6,9,11,0,8,12,5,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step206875 : Forces 13 101 12 [1,3,0,10,6,9,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step298391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298393⟩, True.intro⟩, step298394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298395 : Forces 13 101 13 [1,3,0,10,6,9,0,11,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step298396 : Forces 13 101 13 [1,3,12,10,6,9,0,11,8,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step374767 : Forces 13 101 14 [1,3,0,10,6,9,12,11,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374768 : Forces 13 101 14 [1,3,13,10,6,9,12,11,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step374769 : Forces 13 101 14 [1,3,0,10,6,9,12,11,8,13,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step298397 : Forces 13 101 13 [1,3,0,10,6,9,12,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step374767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374768⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298398 : Forces 13 101 13 [1,3,0,10,6,9,0,11,8,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step206876 : Forces 13 101 12 [1,3,0,10,6,9,0,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step298395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298396⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298397⟩, True.intro⟩, True.intro⟩, step298398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206877 : Forces 13 101 12 [1,3,0,10,6,9,0,0,8,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step131634 : Forces 13 101 11 [1,3,0,10,6,9,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step206873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206874⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206875⟩, step206876⟩, True.intro⟩, step206877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206878 : Forces 13 101 12 [1,3,0,0,6,9,10,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step206879 : Forces 13 101 12 [1,3,11,0,6,9,10,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step298399 : Forces 13 101 13 [1,3,0,11,6,9,10,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step298400 : Forces 13 101 13 [1,3,12,11,6,9,10,0,8,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step374770 : Forces 13 101 14 [1,3,0,11,6,9,10,12,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374771 : Forces 13 101 14 [1,3,13,11,6,9,10,12,8,0,5,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step374772 : Forces 13 101 14 [1,3,0,11,6,9,10,12,8,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step298401 : Forces 13 101 13 [1,3,0,11,6,9,10,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step374770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374771⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298402 : Forces 13 101 13 [1,3,0,11,6,9,10,0,8,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step206880 : Forces 13 101 12 [1,3,0,11,6,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step298399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298401⟩, True.intro⟩, step298402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206881 : Forces 13 101 12 [1,3,0,0,6,9,10,11,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step206882 : Forces 13 101 12 [1,3,0,0,6,9,10,0,8,11,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step131635 : Forces 13 101 11 [1,3,0,0,6,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step206878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206879⟩, step206880⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206881⟩, True.intro⟩, step206882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206883 : Forces 13 101 12 [1,3,0,0,6,9,0,10,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step206884 : Forces 13 101 12 [1,3,11,0,6,9,0,10,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step298403 : Forces 13 101 13 [1,3,0,11,6,9,0,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step298404 : Forces 13 101 13 [1,3,12,11,6,9,0,10,8,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step374773 : Forces 13 101 14 [1,3,0,11,6,9,12,10,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374774 : Forces 13 101 14 [1,3,13,11,6,9,12,10,8,0,5,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step374775 : Forces 13 101 14 [1,3,0,11,6,9,12,10,8,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step298405 : Forces 13 101 13 [1,3,0,11,6,9,12,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step374773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374774⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298406 : Forces 13 101 13 [1,3,0,11,6,9,0,10,8,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step206885 : Forces 13 101 12 [1,3,0,11,6,9,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step298403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298404⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298405⟩, True.intro⟩, True.intro⟩, step298406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298407 : Forces 13 101 13 [1,3,0,0,6,9,11,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step298408 : Forces 13 101 13 [1,3,12,0,6,9,11,10,8,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step298409 : Forces 13 101 13 [1,3,0,12,6,9,11,10,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step298410 : Forces 13 101 13 [1,3,0,0,6,9,11,10,8,12,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step206886 : Forces 13 101 12 [1,3,0,0,6,9,11,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step298407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298408⟩, step298409⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206887 : Forces 13 101 12 [1,3,0,0,6,9,0,10,8,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step131636 : Forces 13 101 11 [1,3,0,0,6,9,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step206883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206884⟩, step206885⟩, True.intro⟩, True.intro⟩, step206886⟩, True.intro⟩, True.intro⟩, step206887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131637 : Forces 13 101 11 [1,3,0,0,6,9,0,0,8,10,5,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step72533 : Forces 13 101 10 [1,3,0,0,6,9,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step131632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131633⟩, step131634⟩, True.intro⟩, True.intro⟩, step131635⟩, step131636⟩, True.intro⟩, step131637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131638 : Forces 13 101 11 [1,3,0,0,6,0,9,0,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step206888 : Forces 13 101 12 [1,3,10,0,6,0,9,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step206889 : Forces 13 101 12 [1,3,10,11,6,0,9,0,8,0,5,2] [] Required := by
  refine priced 10003 [(1429,p 0x1931492a4a0e4473143188),(1428,p 0x8420318c)] ?_
  decide +kernel

theorem step298411 : Forces 13 101 13 [1,3,10,0,6,11,9,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step298412 : Forces 13 101 13 [1,3,10,12,6,11,9,0,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step298413 : Forces 13 101 13 [1,3,10,0,6,11,9,12,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step298414 : Forces 13 101 13 [1,3,10,0,6,11,9,0,8,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step206890 : Forces 13 101 12 [1,3,10,0,6,11,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step298411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step298412⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298413⟩, True.intro⟩, step298414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298415 : Forces 13 101 13 [1,3,10,0,6,0,9,11,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step298416 : Forces 13 101 13 [1,3,10,12,6,0,9,11,8,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step437671 : Forces 13 101 16 [1,3,10,0,6,12,9,11,8,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437672 : Forces 13 101 16 [1,3,10,15,6,12,9,11,8,0,5,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step437673 : Forces 13 101 16 [1,3,10,0,6,12,9,11,8,15,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step416870 : Forces 13 101 15 [1,3,10,0,6,12,9,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step437671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374776 : Forces 13 101 14 [1,3,10,0,6,12,9,11,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step416870
  decide +kernel

theorem step298417 : Forces 13 101 13 [1,3,10,0,6,12,9,11,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step374776
  decide +kernel

theorem step298418 : Forces 13 101 13 [1,3,10,0,6,0,9,11,8,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step206891 : Forces 13 101 12 [1,3,10,0,6,0,9,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step298415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step298416⟩, True.intro⟩, step298417⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298419 : Forces 13 101 13 [1,3,10,0,6,0,9,0,8,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step298420 : Forces 13 101 13 [1,3,10,12,6,0,9,0,8,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step298421 : Forces 13 101 13 [1,3,10,0,6,12,9,0,8,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step437674 : Forces 13 101 16 [1,3,10,0,6,0,9,12,8,11,5,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step437675 : Forces 13 101 16 [1,3,10,15,6,0,9,12,8,11,5,2] [] Required := by
  refine collision 2 5 7 10 31 ?_
  decide +kernel

theorem step437676 : Forces 13 101 16 [1,3,10,0,6,15,9,12,8,11,5,2] [] Required := by
  refine collision 5 7 8 11 24 ?_
  decide +kernel

theorem step416871 : Forces 13 101 15 [1,3,10,0,6,0,9,12,8,11,5,2] [] Required := by
  refine splitGap ?_ step437674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437675⟩, True.intro⟩, step437676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374777 : Forces 13 101 14 [1,3,10,0,6,0,9,12,8,11,5,2] [] Required := by
  refine advance 0 3 ?_ step416871
  decide +kernel

theorem step298422 : Forces 13 101 13 [1,3,10,0,6,0,9,12,8,11,5,2] [] Required := by
  refine advance 1 3 ?_ step374777
  decide +kernel

theorem step206892 : Forces 13 101 12 [1,3,10,0,6,0,9,0,8,11,5,2] [] Required := by
  refine splitGap ?_ step298419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step298420⟩, True.intro⟩, step298421⟩, True.intro⟩, step298422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131639 : Forces 13 101 11 [1,3,10,0,6,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step206888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step206889⟩, True.intro⟩, step206890⟩, True.intro⟩, step206891⟩, True.intro⟩, step206892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206893 : Forces 13 101 12 [1,3,0,10,6,0,9,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step206894 : Forces 13 101 12 [1,3,11,10,6,0,9,0,8,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step298423 : Forces 13 101 13 [1,3,0,10,6,11,9,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step298424 : Forces 13 101 13 [1,3,12,10,6,11,9,0,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step298425 : Forces 13 101 13 [1,3,0,10,6,11,9,12,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step298426 : Forces 13 101 13 [1,3,0,10,6,11,9,0,8,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step206895 : Forces 13 101 12 [1,3,0,10,6,11,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step298423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298425⟩, True.intro⟩, step298426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298427 : Forces 13 101 13 [1,3,0,10,6,0,9,11,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step298428 : Forces 13 101 13 [1,3,12,10,6,0,9,11,8,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step298429 : Forces 13 101 13 [1,3,0,10,6,12,9,11,8,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step298430 : Forces 13 101 13 [1,3,0,10,6,0,9,11,8,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step206896 : Forces 13 101 12 [1,3,0,10,6,0,9,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step298427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298428⟩, True.intro⟩, True.intro⟩, step298429⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206897 : Forces 13 101 12 [1,3,0,10,6,0,9,0,8,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step131640 : Forces 13 101 11 [1,3,0,10,6,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step206893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206894⟩, True.intro⟩, True.intro⟩, step206895⟩, True.intro⟩, step206896⟩, True.intro⟩, step206897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206898 : Forces 13 101 12 [1,3,0,0,6,10,9,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step298431 : Forces 13 101 13 [1,3,11,0,6,10,9,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step374778 : Forces 13 101 14 [1,3,11,12,6,10,9,0,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step374779 : Forces 13 101 14 [1,3,11,12,6,10,9,13,8,0,5,2] [] Required := by
  refine collision 1 5 5 8 32 ?_
  decide +kernel

theorem step374780 : Forces 13 101 14 [1,3,11,12,6,10,9,0,8,13,5,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step298432 : Forces 13 101 13 [1,3,11,12,6,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step374778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374779⟩, True.intro⟩, step374780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374781 : Forces 13 101 14 [1,3,11,0,6,10,9,12,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step374782 : Forces 13 101 14 [1,3,11,13,6,10,9,12,8,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step374783 : Forces 13 101 14 [1,3,11,0,6,10,9,12,8,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step298433 : Forces 13 101 13 [1,3,11,0,6,10,9,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step374781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step374782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298434 : Forces 13 101 13 [1,3,11,0,6,10,9,0,8,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step206899 : Forces 13 101 12 [1,3,11,0,6,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step298431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step298432⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298433⟩, True.intro⟩, step298434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298435 : Forces 13 101 13 [1,3,0,11,6,10,9,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step298436 : Forces 13 101 13 [1,3,12,11,6,10,9,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step374784 : Forces 13 101 14 [1,3,0,11,6,10,9,12,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374785 : Forces 13 101 14 [1,3,13,11,6,10,9,12,8,0,5,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step374786 : Forces 13 101 14 [1,3,0,11,6,10,9,12,8,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step298437 : Forces 13 101 13 [1,3,0,11,6,10,9,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step374784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298438 : Forces 13 101 13 [1,3,0,11,6,10,9,0,8,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step206900 : Forces 13 101 12 [1,3,0,11,6,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step298435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298437⟩, True.intro⟩, step298438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206901 : Forces 13 101 12 [1,3,0,0,6,10,9,11,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step206902 : Forces 13 101 12 [1,3,0,0,6,10,9,0,8,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step131641 : Forces 13 101 11 [1,3,0,0,6,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step206898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206899⟩, step206900⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206901⟩, True.intro⟩, step206902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206903 : Forces 13 101 12 [1,3,0,0,6,0,9,10,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step298439 : Forces 13 101 13 [1,3,11,0,6,0,9,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step298440 : Forces 13 101 13 [1,3,11,12,6,0,9,10,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step298441 : Forces 13 101 13 [1,3,11,0,6,12,9,10,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step298442 : Forces 13 101 13 [1,3,11,0,6,0,9,10,8,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step206904 : Forces 13 101 12 [1,3,11,0,6,0,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step298439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step298440⟩, True.intro⟩, step298441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298443 : Forces 13 101 13 [1,3,0,11,6,0,9,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step298444 : Forces 13 101 13 [1,3,12,11,6,0,9,10,8,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step298445 : Forces 13 101 13 [1,3,0,11,6,12,9,10,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step298446 : Forces 13 101 13 [1,3,0,11,6,0,9,10,8,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step206905 : Forces 13 101 12 [1,3,0,11,6,0,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step298443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298444⟩, True.intro⟩, True.intro⟩, step298445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298447 : Forces 13 101 13 [1,3,0,0,6,11,9,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step374787 : Forces 13 101 14 [1,3,12,0,6,11,9,10,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step374788 : Forces 13 101 14 [1,3,12,13,6,11,9,10,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step374789 : Forces 13 101 14 [1,3,12,0,6,11,9,10,8,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step298448 : Forces 13 101 13 [1,3,12,0,6,11,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step374787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step374788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298449 : Forces 13 101 13 [1,3,0,12,6,11,9,10,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step298450 : Forces 13 101 13 [1,3,0,0,6,11,9,10,8,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step206906 : Forces 13 101 12 [1,3,0,0,6,11,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step298447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298448⟩, step298449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206907 : Forces 13 101 12 [1,3,0,0,6,0,9,10,8,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step131642 : Forces 13 101 11 [1,3,0,0,6,0,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step206903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206904⟩, step206905⟩, True.intro⟩, step206906⟩, True.intro⟩, True.intro⟩, True.intro⟩, step206907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step206908 : Forces 13 101 12 [1,3,0,0,6,0,9,0,8,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step206909 : Forces 13 101 12 [1,3,11,0,6,0,9,0,8,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step206910 : Forces 13 101 12 [1,3,0,11,6,0,9,0,8,10,5,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step206911 : Forces 13 101 12 [1,3,0,0,6,11,9,0,8,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step298451 : Forces 13 101 13 [1,3,0,0,6,0,9,11,8,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step298452 : Forces 13 101 13 [1,3,12,0,6,0,9,11,8,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step298453 : Forces 13 101 13 [1,3,0,12,6,0,9,11,8,10,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step298454 : Forces 13 101 13 [1,3,0,0,6,12,9,11,8,10,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step206912 : Forces 13 101 12 [1,3,0,0,6,0,9,11,8,10,5,2] [] Required := by
  refine splitGap ?_ step298451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298452⟩, step298453⟩, True.intro⟩, step298454⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131643 : Forces 13 101 11 [1,3,0,0,6,0,9,0,8,10,5,2] [] Required := by
  refine splitGap ?_ step206908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step206909⟩, step206910⟩, True.intro⟩, step206911⟩, True.intro⟩, step206912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72534 : Forces 13 101 10 [1,3,0,0,6,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step131638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131639⟩, step131640⟩, True.intro⟩, step131641⟩, True.intro⟩, step131642⟩, True.intro⟩, step131643⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
