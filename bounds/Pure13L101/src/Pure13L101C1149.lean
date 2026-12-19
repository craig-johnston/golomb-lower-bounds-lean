import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step35845 : Forces 13 101 9 [1,0,4,0,3,0,0,6,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step136126 : Forces 13 101 11 [1,8,4,0,3,0,0,6,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step136127 : Forces 13 101 11 [1,8,4,10,3,0,0,6,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step136128 : Forces 13 101 11 [1,8,4,0,3,10,0,6,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step212958 : Forces 13 101 12 [1,8,4,0,3,0,10,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step212959 : Forces 13 101 12 [1,8,4,11,3,0,10,6,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step438871 : Forces 13 101 16 [1,8,4,0,3,11,10,6,0,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step438872 : Forces 13 101 16 [1,8,4,15,3,11,10,6,0,0,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step438873 : Forces 13 101 16 [1,8,4,0,3,11,10,6,15,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step438874 : Forces 13 101 16 [1,8,4,0,3,11,10,6,0,15,5,2] [] Required := by
  refine priced 4 [(1,p 0x132528162906),(2,p 0x4a52)] ?_
  decide +kernel

theorem step419185 : Forces 13 101 15 [1,8,4,0,3,11,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step438871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438873⟩, step438874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378565 : Forces 13 101 14 [1,8,4,0,3,11,10,6,0,0,5,2] [] Required := by
  refine advance 4 6 ?_ step419185
  decide +kernel

theorem step305700 : Forces 13 101 13 [1,8,4,0,3,11,10,6,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step378565
  decide +kernel

theorem step212960 : Forces 13 101 12 [1,8,4,0,3,11,10,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step305700
  decide +kernel

theorem step419186 : Forces 13 101 15 [1,8,4,0,3,0,10,6,11,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step419187 : Forces 13 101 15 [1,8,4,14,3,0,10,6,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step419188 : Forces 13 101 15 [1,8,4,0,3,14,10,6,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step438875 : Forces 13 101 16 [1,8,4,0,3,0,10,6,11,14,5,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step438876 : Forces 13 101 16 [1,8,4,15,3,0,10,6,11,14,5,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step438877 : Forces 13 101 16 [1,8,4,0,3,15,10,6,11,14,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step419189 : Forces 13 101 15 [1,8,4,0,3,0,10,6,11,14,5,2] [] Required := by
  refine splitGap ?_ step438875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438876⟩, True.intro⟩, step438877⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378566 : Forces 13 101 14 [1,8,4,0,3,0,10,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step419186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419187⟩, True.intro⟩, step419188⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305701 : Forces 13 101 13 [1,8,4,0,3,0,10,6,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step378566
  decide +kernel

theorem step212961 : Forces 13 101 12 [1,8,4,0,3,0,10,6,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step305701
  decide +kernel

theorem step212962 : Forces 13 101 12 [1,8,4,0,3,0,10,6,0,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step136129 : Forces 13 101 11 [1,8,4,0,3,0,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step212958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212959⟩, True.intro⟩, step212960⟩, True.intro⟩, True.intro⟩, step212961⟩, step212962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212963 : Forces 13 101 12 [1,8,4,0,3,0,0,6,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step212964 : Forces 13 101 12 [1,8,4,11,3,0,0,6,10,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step212965 : Forces 13 101 12 [1,8,4,0,3,11,0,6,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730839468c41852082902),(1,p 0xa52839ce),(1,p 0x39ce)] ?_
  decide +kernel

theorem step419190 : Forces 13 101 15 [1,8,4,0,3,0,11,6,10,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step419191 : Forces 13 101 15 [1,8,4,14,3,0,11,6,10,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step419192 : Forces 13 101 15 [1,8,4,0,3,14,11,6,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step438878 : Forces 13 101 16 [1,8,4,0,3,0,11,6,10,14,5,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step438879 : Forces 13 101 16 [1,8,4,15,3,0,11,6,10,14,5,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step438880 : Forces 13 101 16 [1,8,4,0,3,15,11,6,10,14,5,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step419193 : Forces 13 101 15 [1,8,4,0,3,0,11,6,10,14,5,2] [] Required := by
  refine splitGap ?_ step438878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438879⟩, True.intro⟩, step438880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378567 : Forces 13 101 14 [1,8,4,0,3,0,11,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step419190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419191⟩, True.intro⟩, step419192⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305702 : Forces 13 101 13 [1,8,4,0,3,0,11,6,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step378567
  decide +kernel

theorem step212966 : Forces 13 101 12 [1,8,4,0,3,0,11,6,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step305702
  decide +kernel

theorem step212967 : Forces 13 101 12 [1,8,4,0,3,0,0,6,10,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step136130 : Forces 13 101 11 [1,8,4,0,3,0,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step212963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212964⟩, True.intro⟩, step212965⟩, step212966⟩, True.intro⟩, True.intro⟩, step212967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136131 : Forces 13 101 11 [1,8,4,0,3,0,0,6,0,10,5,2] [] Required := by
  refine priced 8 [(1,p 0x2a4a5044d18c5162106),(1,p 0x264a5044d18c5162106),(1,p 0x99294113463142108),(1,p 0x1294913463142108)] ?_
  decide +kernel

theorem step76065 : Forces 13 101 10 [1,8,4,0,3,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step136126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136127⟩, True.intro⟩, step136128⟩, step136129⟩, True.intro⟩, step136130⟩, step136131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35846 : Forces 13 101 9 [1,8,4,0,3,0,0,6,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step76065
  decide +kernel

theorem step35847 : Forces 13 101 9 [1,0,4,8,3,0,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(385,p 0x32c9894154c8314418820c3162882),(384,p 0x32c989413447314318818c3162882),(385,p 0xcaa4a504cf18c5122082),(384,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step76066 : Forces 13 101 10 [1,0,4,0,3,8,0,6,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step305703 : Forces 13 101 13 [1,9,4,0,3,8,0,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step305704 : Forces 13 101 13 [1,9,4,12,3,8,0,6,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step438881 : Forces 13 101 16 [1,9,4,0,3,8,12,6,0,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step438882 : Forces 13 101 16 [1,9,4,15,3,8,12,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step446869 : Forces 13 101 17 [1,9,4,0,3,8,12,6,15,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446870 : Forces 13 101 17 [1,9,4,16,3,8,12,6,15,0,5,2] [] Required := by
  refine collision 0 5 6 9 33 ?_
  decide +kernel

theorem step446871 : Forces 13 101 17 [1,9,4,0,3,8,12,6,15,16,5,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step438883 : Forces 13 101 16 [1,9,4,0,3,8,12,6,15,0,5,2] [] Required := by
  refine splitGap ?_ step446869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446870⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438884 : Forces 13 101 16 [1,9,4,0,3,8,12,6,0,15,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step419194 : Forces 13 101 15 [1,9,4,0,3,8,12,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step438881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438883⟩, step438884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378568 : Forces 13 101 14 [1,9,4,0,3,8,12,6,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step419194
  decide +kernel

theorem step305705 : Forces 13 101 13 [1,9,4,0,3,8,12,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step378568
  decide +kernel

theorem step305706 : Forces 13 101 13 [1,9,4,0,3,8,0,6,12,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0xc98a48c520992730939478c41862083102),(435,p 0xc98a48c520992730839468c41852082902),(2173,p 0xa52839ce)] ?_
  decide +kernel

theorem step438885 : Forces 13 101 16 [1,9,4,0,3,8,0,6,0,12,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step438886 : Forces 13 101 16 [1,9,4,15,3,8,0,6,0,12,5,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step446872 : Forces 13 101 17 [1,9,4,0,3,8,15,6,0,12,5,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step446873 : Forces 13 101 17 [1,9,4,16,3,8,15,6,0,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step450683 : Forces 13 101 19 [1,9,4,0,3,8,15,6,16,12,5,2] [18] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step450684 : Forces 13 101 19 [1,9,4,18,3,8,15,6,16,12,5,2] [] Required := by
  refine collision 0 5 8 12 35 ?_
  decide +kernel

theorem step449952 : Forces 13 101 18 [1,9,4,0,3,8,15,6,16,12,5,2] [] Required := by
  refine splitGap ?_ step450683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446874 : Forces 13 101 17 [1,9,4,0,3,8,15,6,16,12,5,2] [] Required := by
  refine advance 9 11 ?_ step449952
  decide +kernel

theorem step438887 : Forces 13 101 16 [1,9,4,0,3,8,15,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step446872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446873⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446874⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438888 : Forces 13 101 16 [1,9,4,0,3,8,0,6,15,12,5,2] [] Required := by
  refine priced 10 [(1,p 0x990730839468c41852082902)] ?_
  decide +kernel

theorem step419195 : Forces 13 101 15 [1,9,4,0,3,8,0,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step438885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438886⟩, True.intro⟩, True.intro⟩, step438887⟩, True.intro⟩, step438888⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378569 : Forces 13 101 14 [1,9,4,0,3,8,0,6,0,12,5,2] [] Required := by
  refine advance 0 3 ?_ step419195
  decide +kernel

theorem step305707 : Forces 13 101 13 [1,9,4,0,3,8,0,6,0,12,5,2] [] Required := by
  refine advance 1 3 ?_ step378569
  decide +kernel

theorem step212968 : Forces 13 101 12 [1,9,4,0,3,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step305703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305704⟩, True.intro⟩, True.intro⟩, step305705⟩, True.intro⟩, step305706⟩, step305707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136132 : Forces 13 101 11 [1,9,4,0,3,8,0,6,0,0,5,2] [] Required := by
  refine advance 4 6 ?_ step212968
  decide +kernel

theorem step76067 : Forces 13 101 10 [1,9,4,0,3,8,0,6,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step136132
  decide +kernel

theorem step76068 : Forces 13 101 10 [1,0,4,9,3,8,0,6,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step76069 : Forces 13 101 10 [1,0,4,0,3,8,9,6,0,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x655252812938d14830e1882),(1,p 0x655252812938b10830e1882)] ?_
  decide +kernel

theorem step76070 : Forces 13 101 10 [1,0,4,0,3,8,0,6,9,0,5,2] [] Required := by
  refine priced 5000 [(86,p 0x19314918a41524e612728d1883162882),(345,p 0x19314918a41324e612728d1883162882),(86,p 0x19314918a41324e612728d1883122082),(259,p 0x52941ce70e1882)] ?_
  decide +kernel

theorem step136133 : Forces 13 101 11 [1,0,4,0,3,8,0,6,0,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step136134 : Forces 13 101 11 [1,10,4,0,3,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step136135 : Forces 13 101 11 [1,0,4,10,3,8,0,6,0,9,5,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step136136 : Forces 13 101 11 [1,0,4,0,3,8,10,6,0,9,5,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step136137 : Forces 13 101 11 [1,0,4,0,3,8,0,6,10,9,5,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step76071 : Forces 13 101 10 [1,0,4,0,3,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step136133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136134⟩, True.intro⟩, step136135⟩, True.intro⟩, True.intro⟩, step136136⟩, True.intro⟩, step136137⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35848 : Forces 13 101 9 [1,0,4,0,3,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step76066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76067⟩, True.intro⟩, step76068⟩, True.intro⟩, True.intro⟩, step76069⟩, True.intro⟩, step76070⟩, step76071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76072 : Forces 13 101 10 [1,0,4,0,3,0,8,6,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step76073 : Forces 13 101 10 [1,9,4,0,3,0,8,6,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step76074 : Forces 13 101 10 [1,0,4,9,3,0,8,6,0,0,5,2] [] Required := by
  refine priced 10002 [(313,p 0x1964c4a05a4e44831439881cc3162882),(187,p 0x1964a4a04a4e44831439881cc3162882),(313,p 0x1964a4a04a4e448314398818c3162882),(437,p 0xcb2525025271e398a18c4162882)] ?_
  decide +kernel

theorem step76075 : Forces 13 101 10 [1,0,4,0,3,9,8,6,0,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x655252812938d14830e1882),(1,p 0x655252812938b10830e1882)] ?_
  decide +kernel

theorem step76076 : Forces 13 101 10 [1,0,4,0,3,0,8,6,9,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x19314918a40c51c992628f1883162882),(454,p 0x19314918a40a51c992628f1883162882)] ?_
  decide +kernel

theorem step76077 : Forces 13 101 10 [1,0,4,0,3,0,8,6,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step35849 : Forces 13 101 9 [1,0,4,0,3,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step76072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76073⟩, True.intro⟩, step76074⟩, True.intro⟩, step76075⟩, True.intro⟩, True.intro⟩, step76076⟩, step76077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35850 : Forces 13 101 9 [1,0,4,0,3,0,0,6,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x32629231482a992628d1883162882)] ?_
  decide +kernel

theorem step76078 : Forces 13 101 10 [1,0,4,0,3,0,0,6,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step76079 : Forces 13 101 10 [1,9,4,0,3,0,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step76080 : Forces 13 101 10 [1,0,4,9,3,0,0,6,0,8,5,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step136138 : Forces 13 101 11 [1,0,4,0,3,9,0,6,0,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step136139 : Forces 13 101 11 [1,10,4,0,3,9,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step136140 : Forces 13 101 11 [1,0,4,10,3,9,0,6,0,8,5,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step136141 : Forces 13 101 11 [1,0,4,0,3,9,10,6,0,8,5,2] [] Required := by
  refine priced 10000 [(714,p 0x19292812938d14830e1882),(1607,p 0xa92940b14830e1882),(179,p 0x25290e1882)] ?_
  decide +kernel

theorem step136142 : Forces 13 101 11 [1,0,4,0,3,9,0,6,10,8,5,2] [] Required := by
  refine priced 10000 [(833,p 0x111ce60e728d18830e1882),(1667,p 0x111ce60e728b10830e1882)] ?_
  decide +kernel

theorem step76081 : Forces 13 101 10 [1,0,4,0,3,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step136138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136139⟩, True.intro⟩, step136140⟩, True.intro⟩, True.intro⟩, step136141⟩, True.intro⟩, step136142⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76082 : Forces 13 101 10 [1,0,4,0,3,0,9,6,0,8,5,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step76083 : Forces 13 101 10 [1,0,4,0,3,0,0,6,9,8,5,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step35851 : Forces 13 101 9 [1,0,4,0,3,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step76078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76079⟩, True.intro⟩, step76080⟩, True.intro⟩, step76081⟩, step76082⟩, True.intro⟩, step76083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16013 : Forces 13 101 8 [1,0,4,0,3,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step35845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35846⟩, True.intro⟩, step35847⟩, True.intro⟩, step35848⟩, step35849⟩, True.intro⟩, step35850⟩, step35851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7339 : Forces 13 101 7 [1,0,4,0,3,0,0,6,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step16013
  decide +kernel

theorem step35852 : Forces 13 101 9 [1,0,4,0,3,0,0,0,6,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step136143 : Forces 13 101 11 [1,8,4,0,3,0,0,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step136144 : Forces 13 101 11 [1,8,4,10,3,0,0,0,6,0,5,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step136145 : Forces 13 101 11 [1,8,4,0,3,10,0,0,6,0,5,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step212969 : Forces 13 101 12 [1,8,4,0,3,0,10,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step212970 : Forces 13 101 12 [1,8,4,11,3,0,10,0,6,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step438889 : Forces 13 101 16 [1,8,4,0,3,11,10,0,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step438890 : Forces 13 101 16 [1,8,4,15,3,11,10,0,6,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step438891 : Forces 13 101 16 [1,8,4,0,3,11,10,15,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step438892 : Forces 13 101 16 [1,8,4,0,3,11,10,0,6,15,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step419196 : Forces 13 101 15 [1,8,4,0,3,11,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step438889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438890⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438891⟩, True.intro⟩, step438892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378570 : Forces 13 101 14 [1,8,4,0,3,11,10,0,6,0,5,2] [] Required := by
  refine advance 4 6 ?_ step419196
  decide +kernel

theorem step305708 : Forces 13 101 13 [1,8,4,0,3,11,10,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step378570
  decide +kernel

theorem step212971 : Forces 13 101 12 [1,8,4,0,3,11,10,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step305708
  decide +kernel

theorem step419197 : Forces 13 101 15 [1,8,4,0,3,0,10,11,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step419198 : Forces 13 101 15 [1,8,4,14,3,0,10,11,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step419199 : Forces 13 101 15 [1,8,4,0,3,14,10,11,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step419200 : Forces 13 101 15 [1,8,4,0,3,0,10,11,6,14,5,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step378571 : Forces 13 101 14 [1,8,4,0,3,0,10,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step419197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419198⟩, True.intro⟩, step419199⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305709 : Forces 13 101 13 [1,8,4,0,3,0,10,11,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step378571
  decide +kernel

theorem step212972 : Forces 13 101 12 [1,8,4,0,3,0,10,11,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step305709
  decide +kernel

theorem step212973 : Forces 13 101 12 [1,8,4,0,3,0,10,0,6,11,5,2] [] Required := by
  refine priced 4 [(1,p 0x990838f1cc5162906),(1,p 0x4210)] ?_
  decide +kernel

theorem step136146 : Forces 13 101 11 [1,8,4,0,3,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step212969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212970⟩, True.intro⟩, step212971⟩, True.intro⟩, step212972⟩, True.intro⟩, step212973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212974 : Forces 13 101 12 [1,8,4,0,3,0,0,10,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step212975 : Forces 13 101 12 [1,8,4,11,3,0,0,10,6,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step212976 : Forces 13 101 12 [1,8,4,0,3,11,0,10,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730839468c41852082902),(1,p 0xa52839ce),(1,p 0x39ce)] ?_
  decide +kernel

theorem step419201 : Forces 13 101 15 [1,8,4,0,3,0,11,10,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step419202 : Forces 13 101 15 [1,8,4,14,3,0,11,10,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step438893 : Forces 13 101 16 [1,8,4,0,3,14,11,10,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438894 : Forces 13 101 16 [1,8,4,15,3,14,11,10,6,0,5,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step438895 : Forces 13 101 16 [1,8,4,0,3,14,11,10,6,15,5,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step419203 : Forces 13 101 15 [1,8,4,0,3,14,11,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step438893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419204 : Forces 13 101 15 [1,8,4,0,3,0,11,10,6,14,5,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step378572 : Forces 13 101 14 [1,8,4,0,3,0,11,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step419201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419202⟩, True.intro⟩, step419203⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305710 : Forces 13 101 13 [1,8,4,0,3,0,11,10,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step378572
  decide +kernel

theorem step212977 : Forces 13 101 12 [1,8,4,0,3,0,11,10,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step305710
  decide +kernel

theorem step212978 : Forces 13 101 12 [1,8,4,0,3,0,0,10,6,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step136147 : Forces 13 101 11 [1,8,4,0,3,0,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step212974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212975⟩, True.intro⟩, step212976⟩, step212977⟩, True.intro⟩, True.intro⟩, step212978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136148 : Forces 13 101 11 [1,8,4,0,3,0,0,0,6,10,5,2] [] Required := by
  refine priced 9999 [(588,p 0x5533c731468a41852082902),(2353,p 0x4d13c63142908)] ?_
  decide +kernel

theorem step76084 : Forces 13 101 10 [1,8,4,0,3,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step136143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136144⟩, True.intro⟩, step136145⟩, step136146⟩, step136147⟩, True.intro⟩, step136148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35853 : Forces 13 101 9 [1,8,4,0,3,0,0,0,6,0,5,2] [] Required := by
  refine advance 0 2 ?_ step76084
  decide +kernel

theorem step35854 : Forces 13 101 9 [1,0,4,8,3,0,0,0,6,0,5,2] [] Required := by
  refine priced 10002 [(179,p 0x3262926534c8314398818c3162882),(516,p 0x193149329a6418a1cc4162882),(22,p 0x193149329a2398a18c4162882),(180,p 0x193149269a2398a18c4162882),(269,p 0x193149269a2398a18c4122082),(22,p 0x1931492699e318a18c4122082),(157,p 0x1929492689e318a18c4122082),(23,p 0x3252924d118c6122082)] ?_
  decide +kernel

theorem step76085 : Forces 13 101 10 [1,0,4,0,3,8,0,0,6,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step305711 : Forces 13 101 13 [1,9,4,0,3,8,0,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step305712 : Forces 13 101 13 [1,9,4,12,3,8,0,0,6,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step438896 : Forces 13 101 16 [1,9,4,0,3,8,12,0,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step438897 : Forces 13 101 16 [1,9,4,15,3,8,12,0,6,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step446875 : Forces 13 101 17 [1,9,4,0,3,8,12,15,6,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446876 : Forces 13 101 17 [1,9,4,16,3,8,12,15,6,0,5,2] [] Required := by
  refine collision 0 5 6 9 33 ?_
  decide +kernel

theorem step446877 : Forces 13 101 17 [1,9,4,0,3,8,12,15,6,16,5,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step438898 : Forces 13 101 16 [1,9,4,0,3,8,12,15,6,0,5,2] [] Required := by
  refine splitGap ?_ step446875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438899 : Forces 13 101 16 [1,9,4,0,3,8,12,0,6,15,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step419205 : Forces 13 101 15 [1,9,4,0,3,8,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step438896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438897⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438898⟩, True.intro⟩, step438899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378573 : Forces 13 101 14 [1,9,4,0,3,8,12,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step419205
  decide +kernel

theorem step305713 : Forces 13 101 13 [1,9,4,0,3,8,12,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step378573
  decide +kernel

theorem step305714 : Forces 13 101 13 [1,9,4,0,3,8,0,12,6,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0xc98a48c520992730939478c41862083102),(435,p 0xc98a48c520992730839468c41852082902),(2173,p 0xa52839ce)] ?_
  decide +kernel

theorem step305715 : Forces 13 101 13 [1,9,4,0,3,8,0,0,6,12,5,2] [] Required := by
  refine priced 5 [(1,p 0x9a239cc1ce51a2906),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step212979 : Forces 13 101 12 [1,9,4,0,3,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step305711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305712⟩, True.intro⟩, True.intro⟩, step305713⟩, step305714⟩, True.intro⟩, step305715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136149 : Forces 13 101 11 [1,9,4,0,3,8,0,0,6,0,5,2] [] Required := by
  refine advance 4 6 ?_ step212979
  decide +kernel

theorem step76086 : Forces 13 101 10 [1,9,4,0,3,8,0,0,6,0,5,2] [] Required := by
  refine advance 0 2 ?_ step136149
  decide +kernel

theorem step76087 : Forces 13 101 10 [1,0,4,9,3,8,0,0,6,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step136150 : Forces 13 101 11 [1,0,4,0,3,8,9,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step136151 : Forces 13 101 11 [1,10,4,0,3,8,9,0,6,0,5,2] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step136152 : Forces 13 101 11 [1,0,4,10,3,8,9,0,6,0,5,2] [] Required := by
  refine collision 2 5 5 7 17 ?_
  decide +kernel

theorem step136153 : Forces 13 101 11 [1,0,4,0,3,8,9,10,6,0,5,2] [] Required := by
  refine priced 10000 [(909,p 0x326292314816a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step136154 : Forces 13 101 11 [1,0,4,0,3,8,9,0,6,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step76088 : Forces 13 101 10 [1,0,4,0,3,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step136150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136151⟩, True.intro⟩, step136152⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136153⟩, True.intro⟩, step136154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76089 : Forces 13 101 10 [1,0,4,0,3,8,0,9,6,0,5,2] [] Required := by
  refine priced 5000 [(86,p 0x19314918a41524e612728d1883162882),(345,p 0x19314918a41324e612728d1883162882),(86,p 0x19314918a41324e612728d1883122082),(259,p 0x52941ce70e1882)] ?_
  decide +kernel

theorem step76090 : Forces 13 101 10 [1,0,4,0,3,8,0,0,6,9,5,2] [] Required := by
  refine priced 4 [(1,p 0x5511ce60e728b14830e1882)] ?_
  decide +kernel

theorem step35855 : Forces 13 101 9 [1,0,4,0,3,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step76085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76086⟩, True.intro⟩, step76087⟩, True.intro⟩, True.intro⟩, step76088⟩, step76089⟩, True.intro⟩, step76090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76091 : Forces 13 101 10 [1,0,4,0,3,0,8,0,6,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step212980 : Forces 13 101 12 [1,9,4,0,3,0,8,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step212981 : Forces 13 101 12 [1,9,4,11,3,0,8,0,6,0,5,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step212982 : Forces 13 101 12 [1,9,4,0,3,11,8,0,6,0,5,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step305716 : Forces 13 101 13 [1,9,4,0,3,0,8,11,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step305717 : Forces 13 101 13 [1,9,4,12,3,0,8,11,6,0,5,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step446878 : Forces 13 101 17 [1,9,4,0,3,12,8,11,6,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446879 : Forces 13 101 17 [1,9,4,16,3,12,8,11,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step446880 : Forces 13 101 17 [1,9,4,0,3,12,8,11,6,16,5,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step438900 : Forces 13 101 16 [1,9,4,0,3,12,8,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step446878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419206 : Forces 13 101 15 [1,9,4,0,3,12,8,11,6,0,5,2] [] Required := by
  refine advance 4 6 ?_ step438900
  decide +kernel

theorem step378574 : Forces 13 101 14 [1,9,4,0,3,12,8,11,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step419206
  decide +kernel

theorem step305718 : Forces 13 101 13 [1,9,4,0,3,12,8,11,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step378574
  decide +kernel

theorem step305719 : Forces 13 101 13 [1,9,4,0,3,0,8,11,6,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step212983 : Forces 13 101 12 [1,9,4,0,3,0,8,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step305716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305717⟩, True.intro⟩, step305718⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212984 : Forces 13 101 12 [1,9,4,0,3,0,8,0,6,11,5,2] [] Required := by
  refine priced 4 [(1,p 0x990838f1cc5162906),(1,p 0x4210)] ?_
  decide +kernel

theorem step136155 : Forces 13 101 11 [1,9,4,0,3,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step212980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212981⟩, True.intro⟩, step212982⟩, True.intro⟩, step212983⟩, True.intro⟩, step212984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76092 : Forces 13 101 10 [1,9,4,0,3,0,8,0,6,0,5,2] [] Required := by
  refine advance 0 2 ?_ step136155
  decide +kernel

theorem step76093 : Forces 13 101 10 [1,0,4,9,3,0,8,0,6,0,5,2] [] Required := by
  refine priced 10000 [(833,p 0xc98a499250726418a1cc4162882),(417,p 0xc98a49325071e398a18c4162882)] ?_
  decide +kernel

theorem step136156 : Forces 13 101 11 [1,0,4,0,3,9,8,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step378575 : Forces 13 101 14 [1,10,4,0,3,9,8,0,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step378576 : Forces 13 101 14 [1,10,4,13,3,9,8,0,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step446881 : Forces 13 101 17 [1,10,4,0,3,9,8,13,6,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446882 : Forces 13 101 17 [1,10,4,16,3,9,8,13,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step446883 : Forces 13 101 17 [1,10,4,0,3,9,8,13,6,16,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step438901 : Forces 13 101 16 [1,10,4,0,3,9,8,13,6,0,5,2] [] Required := by
  refine splitGap ?_ step446881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419207 : Forces 13 101 15 [1,10,4,0,3,9,8,13,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step438901
  decide +kernel

theorem step378577 : Forces 13 101 14 [1,10,4,0,3,9,8,13,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step419207
  decide +kernel

theorem step378578 : Forces 13 101 14 [1,10,4,0,3,9,8,0,6,13,5,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step305720 : Forces 13 101 13 [1,10,4,0,3,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step378575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378576⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378577⟩, True.intro⟩, step378578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212985 : Forces 13 101 12 [1,10,4,0,3,9,8,0,6,0,5,2] [] Required := by
  refine advance 4 6 ?_ step305720
  decide +kernel

theorem step136157 : Forces 13 101 11 [1,10,4,0,3,9,8,0,6,0,5,2] [] Required := by
  refine advance 0 2 ?_ step212985
  decide +kernel

theorem step136158 : Forces 13 101 11 [1,0,4,10,3,9,8,0,6,0,5,2] [] Required := by
  refine collision 2 5 5 7 17 ?_
  decide +kernel

theorem step136159 : Forces 13 101 11 [1,0,4,0,3,9,8,10,6,0,5,2] [] Required := by
  refine priced 10000 [(833,p 0x326292314818a38f1c83162882),(834,p 0xe1882)] ?_
  decide +kernel

theorem step136160 : Forces 13 101 11 [1,0,4,0,3,9,8,0,6,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step76094 : Forces 13 101 10 [1,0,4,0,3,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step136156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136157⟩, True.intro⟩, step136158⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136159⟩, True.intro⟩, step136160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76095 : Forces 13 101 10 [1,0,4,0,3,0,8,9,6,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x19314918a40c51c992628f1883162882),(454,p 0x19314918a40a51c992628f1883162882)] ?_
  decide +kernel

theorem step76096 : Forces 13 101 10 [1,0,4,0,3,0,8,0,6,9,5,2] [] Required := by
  refine priced 4 [(1,p 0x4c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step35856 : Forces 13 101 9 [1,0,4,0,3,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step76091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76092⟩, True.intro⟩, step76093⟩, True.intro⟩, step76094⟩, True.intro⟩, step76095⟩, True.intro⟩, step76096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35857 : Forces 13 101 9 [1,0,4,0,3,0,0,8,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x32629231482a992628d1883162882)] ?_
  decide +kernel

theorem step35858 : Forces 13 101 9 [1,0,4,0,3,0,0,0,6,8,5,2] [] Required := by
  refine priced 4 [(1,p 0x9a278e628b14830e1882)] ?_
  decide +kernel

theorem step16014 : Forces 13 101 8 [1,0,4,0,3,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step35852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35853⟩, True.intro⟩, step35854⟩, True.intro⟩, step35855⟩, step35856⟩, step35857⟩, True.intro⟩, step35858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7340 : Forces 13 101 7 [1,0,4,0,3,0,0,0,6,0,5,2] [] Required := by
  refine advance 10 12 ?_ step16014
  decide +kernel

theorem step35859 : Forces 13 101 9 [1,0,4,0,3,0,0,0,0,6,5,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f1483162882),(1,p 0x329a688e628d1083122082),(1,p 0x9a689e318a14840e1882)] ?_
  decide +kernel

theorem step35860 : Forces 13 101 9 [1,8,4,0,3,0,0,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 12 13 ?_
  decide +kernel

theorem step35861 : Forces 13 101 9 [1,0,4,8,3,0,0,0,0,6,5,2] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step35862 : Forces 13 101 9 [1,0,4,0,3,8,0,0,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step76097 : Forces 13 101 10 [1,0,4,0,3,0,8,0,0,6,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step76098 : Forces 13 101 10 [1,9,4,0,3,0,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step76099 : Forces 13 101 10 [1,0,4,9,3,0,8,0,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step76100 : Forces 13 101 10 [1,0,4,0,3,9,8,0,0,6,5,2] [] Required := by
  refine priced 20 [(1,p 0xca6420e210610828d14830e1882),(1,p 0xca6420e210610828b14830e1882),(1,p 0xba6420e210610828b14830e1882),(1,p 0x2e990838b14830e1882),(1,p 0x2a890838b10830e1882)] ?_
  decide +kernel

theorem step136161 : Forces 13 101 11 [1,0,4,0,3,0,8,9,0,6,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step136162 : Forces 13 101 11 [1,10,4,0,3,0,8,9,0,6,5,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step136163 : Forces 13 101 11 [1,0,4,10,3,0,8,9,0,6,5,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step136164 : Forces 13 101 11 [1,0,4,0,3,10,8,9,0,6,5,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step136165 : Forces 13 101 11 [1,0,4,0,3,0,8,9,10,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step76101 : Forces 13 101 10 [1,0,4,0,3,0,8,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step136161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136162⟩, True.intro⟩, step136163⟩, True.intro⟩, step136164⟩, True.intro⟩, True.intro⟩, step136165⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76102 : Forces 13 101 10 [1,0,4,0,3,0,8,0,9,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x4c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step35863 : Forces 13 101 9 [1,0,4,0,3,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step76097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76098⟩, True.intro⟩, step76099⟩, True.intro⟩, step76100⟩, True.intro⟩, step76101⟩, step76102⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76103 : Forces 13 101 10 [1,0,4,0,3,0,0,8,0,6,5,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step76104 : Forces 13 101 10 [1,9,4,0,3,0,0,8,0,6,5,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step76105 : Forces 13 101 10 [1,0,4,9,3,0,0,8,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step136166 : Forces 13 101 11 [1,0,4,0,3,9,0,8,0,6,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step136167 : Forces 13 101 11 [1,10,4,0,3,9,0,8,0,6,5,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step136168 : Forces 13 101 11 [1,0,4,10,3,9,0,8,0,6,5,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step136169 : Forces 13 101 11 [1,0,4,0,3,9,10,8,0,6,5,2] [] Required := by
  refine priced 10000 [(714,p 0x19292812938d14830e1882),(1607,p 0xa92940b14830e1882),(179,p 0x25290e1882)] ?_
  decide +kernel

theorem step136170 : Forces 13 101 11 [1,0,4,0,3,9,0,8,10,6,5,2] [] Required := by
  refine priced 10000 [(833,p 0x111ce60e728d18830e1882),(1667,p 0x111ce60e728b10830e1882)] ?_
  decide +kernel

theorem step76106 : Forces 13 101 10 [1,0,4,0,3,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step136166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136167⟩, True.intro⟩, step136168⟩, True.intro⟩, True.intro⟩, step136169⟩, True.intro⟩, step136170⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136171 : Forces 13 101 11 [1,0,4,0,3,0,9,8,0,6,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step136172 : Forces 13 101 11 [1,10,4,0,3,0,9,8,0,6,5,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step136173 : Forces 13 101 11 [1,0,4,10,3,0,9,8,0,6,5,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step136174 : Forces 13 101 11 [1,0,4,0,3,10,9,8,0,6,5,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step136175 : Forces 13 101 11 [1,0,4,0,3,0,9,8,10,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step76107 : Forces 13 101 10 [1,0,4,0,3,0,9,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step136171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136172⟩, True.intro⟩, step136173⟩, True.intro⟩, step136174⟩, True.intro⟩, True.intro⟩, step136175⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76108 : Forces 13 101 10 [1,0,4,0,3,0,0,8,9,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step35864 : Forces 13 101 9 [1,0,4,0,3,0,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step76103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76104⟩, True.intro⟩, step76105⟩, True.intro⟩, step76106⟩, step76107⟩, True.intro⟩, step76108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35865 : Forces 13 101 9 [1,0,4,0,3,0,0,0,8,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x9a278e628b14830e1882)] ?_
  decide +kernel

theorem step16015 : Forces 13 101 8 [1,0,4,0,3,0,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step35859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35860⟩, True.intro⟩, step35861⟩, True.intro⟩, step35862⟩, step35863⟩, step35864⟩, step35865⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7341 : Forces 13 101 7 [1,0,4,0,3,0,0,0,0,6,5,2] [] Required := by
  refine advance 10 12 ?_ step16015
  decide +kernel

theorem step932 : Forces 13 101 5 [1,0,0,4,3,0,0,0,0,0,0,2] [] Required := by
  refine priced 9999 [(329,p 0x32cb2caa89062883106962882),(66,p 0x32cb2ca689062883105962882),(263,p 0x32cb2ca689062873105962882),(66,p 0x32cb2aa689062873105962882),(197,p 0x32cb2aa688e62873105962882),(197,p 0x32cb29a688e62873105922082),(724,p 0x1955344f18c60a1082)] ?_
  decide +kernel

theorem step2925 : Forces 13 101 6 [1,0,0,0,3,4,0,0,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32cb2ca649cc20e51e5962882),(1,p 0x32cb29a641cc1ce51a4922082),(1,p 0x196534d11ce61638e1882)] ?_
  decide +kernel

end Pure13L101
