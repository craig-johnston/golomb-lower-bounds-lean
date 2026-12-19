import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step82996 : Forces 13 101 10 [1,7,0,0,0,5,0,3,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step143800 : Forces 13 101 11 [1,7,9,0,0,5,0,3,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step221776 : Forces 13 101 12 [1,7,9,10,0,5,0,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step221777 : Forces 13 101 12 [1,7,9,10,11,5,0,3,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step221778 : Forces 13 101 12 [1,7,9,10,0,5,11,3,0,0,4,2] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step314936 : Forces 13 101 13 [1,7,9,10,0,5,0,3,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step314937 : Forces 13 101 13 [1,7,9,10,12,5,0,3,11,0,4,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step314938 : Forces 13 101 13 [1,7,9,10,0,5,12,3,11,0,4,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step314939 : Forces 13 101 13 [1,7,9,10,0,5,0,3,11,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step221779 : Forces 13 101 12 [1,7,9,10,0,5,0,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step314936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314937⟩, True.intro⟩, step314938⟩, True.intro⟩, True.intro⟩, step314939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221780 : Forces 13 101 12 [1,7,9,10,0,5,0,3,0,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step143801 : Forces 13 101 11 [1,7,9,10,0,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221777⟩, True.intro⟩, step221778⟩, True.intro⟩, step221779⟩, step221780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221781 : Forces 13 101 12 [1,7,9,0,10,5,0,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step314940 : Forces 13 101 13 [1,7,9,11,10,5,0,3,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step314941 : Forces 13 101 13 [1,7,9,11,10,5,12,3,0,0,4,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step314942 : Forces 13 101 13 [1,7,9,11,10,5,0,3,12,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step314943 : Forces 13 101 13 [1,7,9,11,10,5,0,3,0,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step221782 : Forces 13 101 12 [1,7,9,11,10,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step314940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314941⟩, True.intro⟩, step314942⟩, step314943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221783 : Forces 13 101 12 [1,7,9,0,10,5,11,3,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step314944 : Forces 13 101 13 [1,7,9,0,10,5,0,3,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step385296 : Forces 13 101 14 [1,7,9,12,10,5,0,3,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step385297 : Forces 13 101 14 [1,7,9,12,10,5,13,3,11,0,4,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step385298 : Forces 13 101 14 [1,7,9,12,10,5,0,3,11,13,4,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step314945 : Forces 13 101 13 [1,7,9,12,10,5,0,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step385296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385297⟩, True.intro⟩, True.intro⟩, step385298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314946 : Forces 13 101 13 [1,7,9,0,10,5,12,3,11,0,4,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step314947 : Forces 13 101 13 [1,7,9,0,10,5,0,3,11,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step221784 : Forces 13 101 12 [1,7,9,0,10,5,0,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step314944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step314945⟩, True.intro⟩, True.intro⟩, step314946⟩, True.intro⟩, True.intro⟩, step314947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221785 : Forces 13 101 12 [1,7,9,0,10,5,0,3,0,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step143802 : Forces 13 101 11 [1,7,9,0,10,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step221782⟩, True.intro⟩, True.intro⟩, step221783⟩, True.intro⟩, step221784⟩, step221785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143803 : Forces 13 101 11 [1,7,9,0,0,5,10,3,0,0,4,2] [] Required := by
  refine priced 10 [(2,p 0x32992940949c6962106),(1,p 0x194c94a06922106),(1,p 0x154c94a06922106)] ?_
  decide +kernel

theorem step221786 : Forces 13 101 12 [1,7,9,0,0,5,0,3,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step314948 : Forces 13 101 13 [1,7,9,11,0,5,0,3,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step314949 : Forces 13 101 13 [1,7,9,11,12,5,0,3,10,0,4,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step314950 : Forces 13 101 13 [1,7,9,11,0,5,12,3,10,0,4,2] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step314951 : Forces 13 101 13 [1,7,9,11,0,5,0,3,10,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step221787 : Forces 13 101 12 [1,7,9,11,0,5,0,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step314948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314949⟩, True.intro⟩, step314950⟩, True.intro⟩, True.intro⟩, step314951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221788 : Forces 13 101 12 [1,7,9,0,11,5,0,3,10,0,4,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step221789 : Forces 13 101 12 [1,7,9,0,0,5,11,3,10,0,4,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step221790 : Forces 13 101 12 [1,7,9,0,0,5,0,3,10,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step143804 : Forces 13 101 11 [1,7,9,0,0,5,0,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step221786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step221787⟩, step221788⟩, True.intro⟩, step221789⟩, True.intro⟩, True.intro⟩, step221790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143805 : Forces 13 101 11 [1,7,9,0,0,5,0,3,0,10,4,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step82997 : Forces 13 101 10 [1,7,9,0,0,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step143800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143801⟩, step143802⟩, True.intro⟩, step143803⟩, True.intro⟩, step143804⟩, step143805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143806 : Forces 13 101 11 [1,7,0,9,0,5,0,3,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step221791 : Forces 13 101 12 [1,7,10,9,0,5,0,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step314952 : Forces 13 101 13 [1,7,10,9,11,5,0,3,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step314953 : Forces 13 101 13 [1,7,10,9,11,5,12,3,0,0,4,2] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step314954 : Forces 13 101 13 [1,7,10,9,11,5,0,3,12,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step314955 : Forces 13 101 13 [1,7,10,9,11,5,0,3,0,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step221792 : Forces 13 101 12 [1,7,10,9,11,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step314952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314953⟩, True.intro⟩, step314954⟩, step314955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221793 : Forces 13 101 12 [1,7,10,9,0,5,11,3,0,0,4,2] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step314956 : Forces 13 101 13 [1,7,10,9,0,5,0,3,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step314957 : Forces 13 101 13 [1,7,10,9,12,5,0,3,11,0,4,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step314958 : Forces 13 101 13 [1,7,10,9,0,5,12,3,11,0,4,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step314959 : Forces 13 101 13 [1,7,10,9,0,5,0,3,11,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step221794 : Forces 13 101 12 [1,7,10,9,0,5,0,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step314956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314957⟩, True.intro⟩, step314958⟩, True.intro⟩, True.intro⟩, step314959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221795 : Forces 13 101 12 [1,7,10,9,0,5,0,3,0,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step143807 : Forces 13 101 11 [1,7,10,9,0,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221792⟩, True.intro⟩, step221793⟩, True.intro⟩, step221794⟩, step221795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221796 : Forces 13 101 12 [1,7,0,9,10,5,0,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step221797 : Forces 13 101 12 [1,7,11,9,10,5,0,3,0,0,4,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step221798 : Forces 13 101 12 [1,7,0,9,10,5,11,3,0,0,4,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step314960 : Forces 13 101 13 [1,7,0,9,10,5,0,3,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step314961 : Forces 13 101 13 [1,7,12,9,10,5,0,3,11,0,4,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step314962 : Forces 13 101 13 [1,7,0,9,10,5,12,3,11,0,4,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step385299 : Forces 13 101 14 [1,7,0,9,10,5,0,3,11,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step385300 : Forces 13 101 14 [1,7,13,9,10,5,0,3,11,12,4,2] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step385301 : Forces 13 101 14 [1,7,0,9,10,5,13,3,11,12,4,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step314963 : Forces 13 101 13 [1,7,0,9,10,5,0,3,11,12,4,2] [] Required := by
  refine splitGap ?_ step385299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385300⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221799 : Forces 13 101 12 [1,7,0,9,10,5,0,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step314960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314961⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314962⟩, True.intro⟩, True.intro⟩, step314963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221800 : Forces 13 101 12 [1,7,0,9,10,5,0,3,0,11,4,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step143808 : Forces 13 101 11 [1,7,0,9,10,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221797⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221798⟩, True.intro⟩, step221799⟩, step221800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221801 : Forces 13 101 12 [1,7,0,9,0,5,10,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step221802 : Forces 13 101 12 [1,7,11,9,0,5,10,3,0,0,4,2] [] Required := by
  refine collision 1 3 5 8 18 ?_
  decide +kernel

theorem step314964 : Forces 13 101 13 [1,7,0,9,11,5,10,3,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step314965 : Forces 13 101 13 [1,7,12,9,11,5,10,3,0,0,4,2] [] Required := by
  refine collision 0 4 4 8 29 ?_
  decide +kernel

theorem step314966 : Forces 13 101 13 [1,7,0,9,11,5,10,3,12,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step314967 : Forces 13 101 13 [1,7,0,9,11,5,10,3,0,12,4,2] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step221803 : Forces 13 101 12 [1,7,0,9,11,5,10,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step314964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314965⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314966⟩, step314967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314968 : Forces 13 101 13 [1,7,0,9,0,5,10,3,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step314969 : Forces 13 101 13 [1,7,12,9,0,5,10,3,11,0,4,2] [] Required := by
  refine collision 0 4 5 9 29 ?_
  decide +kernel

theorem step314970 : Forces 13 101 13 [1,7,0,9,12,5,10,3,11,0,4,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e34618830c2),(2,p 0xc98a48c520528e34518828c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step314971 : Forces 13 101 13 [1,7,0,9,0,5,10,3,11,12,4,2] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step221804 : Forces 13 101 12 [1,7,0,9,0,5,10,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step314968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314969⟩, True.intro⟩, step314970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221805 : Forces 13 101 12 [1,7,0,9,0,5,10,3,0,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step143809 : Forces 13 101 11 [1,7,0,9,0,5,10,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221802⟩, True.intro⟩, step221803⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221804⟩, step221805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221806 : Forces 13 101 12 [1,7,0,9,0,5,0,3,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step314972 : Forces 13 101 13 [1,7,11,9,0,5,0,3,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step422762 : Forces 13 101 15 [1,7,11,9,12,5,0,3,10,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step422763 : Forces 13 101 15 [1,7,11,9,12,5,14,3,10,0,4,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step422764 : Forces 13 101 15 [1,7,11,9,12,5,0,3,10,14,4,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step385302 : Forces 13 101 14 [1,7,11,9,12,5,0,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step422762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422763⟩, True.intro⟩, True.intro⟩, step422764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314973 : Forces 13 101 13 [1,7,11,9,12,5,0,3,10,0,4,2] [] Required := by
  refine advance 7 9 ?_ step385302
  decide +kernel

theorem step314974 : Forces 13 101 13 [1,7,11,9,0,5,12,3,10,0,4,2] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step314975 : Forces 13 101 13 [1,7,11,9,0,5,0,3,10,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step221807 : Forces 13 101 12 [1,7,11,9,0,5,0,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step314972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314973⟩, True.intro⟩, step314974⟩, True.intro⟩, True.intro⟩, step314975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314976 : Forces 13 101 13 [1,7,0,9,11,5,0,3,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step314977 : Forces 13 101 13 [1,7,12,9,11,5,0,3,10,0,4,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step314978 : Forces 13 101 13 [1,7,0,9,11,5,12,3,10,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step314979 : Forces 13 101 13 [1,7,0,9,11,5,0,3,10,12,4,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step221808 : Forces 13 101 12 [1,7,0,9,11,5,0,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step314976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314977⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314978⟩, True.intro⟩, True.intro⟩, step314979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314980 : Forces 13 101 13 [1,7,0,9,0,5,11,3,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step314981 : Forces 13 101 13 [1,7,12,9,0,5,11,3,10,0,4,2] [] Required := by
  refine collision 0 4 5 9 29 ?_
  decide +kernel

theorem step314982 : Forces 13 101 13 [1,7,0,9,12,5,11,3,10,0,4,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e34618830c2),(2,p 0xc98a48c520528e34518828c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step314983 : Forces 13 101 13 [1,7,0,9,0,5,11,3,10,12,4,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step221809 : Forces 13 101 12 [1,7,0,9,0,5,11,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step314980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314981⟩, True.intro⟩, step314982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221810 : Forces 13 101 12 [1,7,0,9,0,5,0,3,10,11,4,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step143810 : Forces 13 101 11 [1,7,0,9,0,5,0,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step221806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221807⟩, True.intro⟩, step221808⟩, True.intro⟩, step221809⟩, True.intro⟩, True.intro⟩, step221810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221811 : Forces 13 101 12 [1,7,0,9,0,5,0,3,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step314984 : Forces 13 101 13 [1,7,11,9,0,5,0,3,0,10,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step385303 : Forces 13 101 14 [1,7,11,9,12,5,0,3,0,10,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step385304 : Forces 13 101 14 [1,7,11,9,12,5,13,3,0,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step385305 : Forces 13 101 14 [1,7,11,9,12,5,0,3,13,10,4,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step314985 : Forces 13 101 13 [1,7,11,9,12,5,0,3,0,10,4,2] [] Required := by
  refine splitGap ?_ step385303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385304⟩, True.intro⟩, step385305⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314986 : Forces 13 101 13 [1,7,11,9,0,5,12,3,0,10,4,2] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step314987 : Forces 13 101 13 [1,7,11,9,0,5,0,3,12,10,4,2] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step221812 : Forces 13 101 12 [1,7,11,9,0,5,0,3,0,10,4,2] [] Required := by
  refine splitGap ?_ step314984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314985⟩, True.intro⟩, step314986⟩, True.intro⟩, step314987⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221813 : Forces 13 101 12 [1,7,0,9,11,5,0,3,0,10,4,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step221814 : Forces 13 101 12 [1,7,0,9,0,5,11,3,0,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step221815 : Forces 13 101 12 [1,7,0,9,0,5,0,3,11,10,4,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step143811 : Forces 13 101 11 [1,7,0,9,0,5,0,3,0,10,4,2] [] Required := by
  refine splitGap ?_ step221811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221812⟩, True.intro⟩, step221813⟩, True.intro⟩, step221814⟩, True.intro⟩, step221815⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82998 : Forces 13 101 10 [1,7,0,9,0,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step143806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143807⟩, True.intro⟩, step143808⟩, True.intro⟩, step143809⟩, True.intro⟩, step143810⟩, step143811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143812 : Forces 13 101 11 [1,7,0,0,9,5,0,3,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step221816 : Forces 13 101 12 [1,7,10,0,9,5,0,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step314988 : Forces 13 101 13 [1,7,10,11,9,5,0,3,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step314989 : Forces 13 101 13 [1,7,10,11,9,5,12,3,0,0,4,2] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step314990 : Forces 13 101 13 [1,7,10,11,9,5,0,3,12,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step314991 : Forces 13 101 13 [1,7,10,11,9,5,0,3,0,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step221817 : Forces 13 101 12 [1,7,10,11,9,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step314988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314989⟩, True.intro⟩, step314990⟩, step314991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221818 : Forces 13 101 12 [1,7,10,0,9,5,11,3,0,0,4,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step221819 : Forces 13 101 12 [1,7,10,0,9,5,0,3,11,0,4,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step221820 : Forces 13 101 12 [1,7,10,0,9,5,0,3,0,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step143813 : Forces 13 101 11 [1,7,10,0,9,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step221817⟩, True.intro⟩, True.intro⟩, step221818⟩, True.intro⟩, step221819⟩, step221820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221821 : Forces 13 101 12 [1,7,0,10,9,5,0,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step221822 : Forces 13 101 12 [1,7,11,10,9,5,0,3,0,0,4,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step221823 : Forces 13 101 12 [1,7,0,10,9,5,11,3,0,0,4,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step221824 : Forces 13 101 12 [1,7,0,10,9,5,0,3,11,0,4,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step314992 : Forces 13 101 13 [1,7,0,10,9,5,0,3,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step314993 : Forces 13 101 13 [1,7,12,10,9,5,0,3,0,11,4,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step314994 : Forces 13 101 13 [1,7,0,10,9,5,12,3,0,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step314995 : Forces 13 101 13 [1,7,0,10,9,5,0,3,12,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step221825 : Forces 13 101 12 [1,7,0,10,9,5,0,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step314992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314993⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314994⟩, True.intro⟩, step314995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143814 : Forces 13 101 11 [1,7,0,10,9,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221822⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221823⟩, True.intro⟩, step221824⟩, step221825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221826 : Forces 13 101 12 [1,7,0,0,9,5,10,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step221827 : Forces 13 101 12 [1,7,11,0,9,5,10,3,0,0,4,2] [] Required := by
  refine collision 1 3 5 8 18 ?_
  decide +kernel

theorem step314996 : Forces 13 101 13 [1,7,0,11,9,5,10,3,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step314997 : Forces 13 101 13 [1,7,12,11,9,5,10,3,0,0,4,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step314998 : Forces 13 101 13 [1,7,0,11,9,5,10,3,12,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step314999 : Forces 13 101 13 [1,7,0,11,9,5,10,3,0,12,4,2] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step221828 : Forces 13 101 12 [1,7,0,11,9,5,10,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step314996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314998⟩, step314999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221829 : Forces 13 101 12 [1,7,0,0,9,5,10,3,11,0,4,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step221830 : Forces 13 101 12 [1,7,0,0,9,5,10,3,0,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step143815 : Forces 13 101 11 [1,7,0,0,9,5,10,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221827⟩, step221828⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221829⟩, step221830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221831 : Forces 13 101 12 [1,7,0,0,9,5,0,3,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step315000 : Forces 13 101 13 [1,7,11,0,9,5,0,3,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step440486 : Forces 13 101 16 [1,7,11,12,9,5,0,3,10,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step440487 : Forces 13 101 16 [1,7,11,12,9,5,15,3,10,0,4,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step440488 : Forces 13 101 16 [1,7,11,12,9,5,0,3,10,15,4,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step422765 : Forces 13 101 15 [1,7,11,12,9,5,0,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step440486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440487⟩, True.intro⟩, True.intro⟩, step440488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385306 : Forces 13 101 14 [1,7,11,12,9,5,0,3,10,0,4,2] [] Required := by
  refine advance 4 6 ?_ step422765
  decide +kernel

theorem step315001 : Forces 13 101 13 [1,7,11,12,9,5,0,3,10,0,4,2] [] Required := by
  refine advance 7 9 ?_ step385306
  decide +kernel

theorem step315002 : Forces 13 101 13 [1,7,11,0,9,5,12,3,10,0,4,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step315003 : Forces 13 101 13 [1,7,11,0,9,5,0,3,10,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step221832 : Forces 13 101 12 [1,7,11,0,9,5,0,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step315000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step315001⟩, True.intro⟩, True.intro⟩, step315002⟩, True.intro⟩, True.intro⟩, step315003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315004 : Forces 13 101 13 [1,7,0,11,9,5,0,3,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step315005 : Forces 13 101 13 [1,7,12,11,9,5,0,3,10,0,4,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step315006 : Forces 13 101 13 [1,7,0,11,9,5,12,3,10,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step315007 : Forces 13 101 13 [1,7,0,11,9,5,0,3,10,12,4,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step221833 : Forces 13 101 12 [1,7,0,11,9,5,0,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step315004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315005⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315006⟩, True.intro⟩, True.intro⟩, step315007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221834 : Forces 13 101 12 [1,7,0,0,9,5,11,3,10,0,4,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step221835 : Forces 13 101 12 [1,7,0,0,9,5,0,3,10,11,4,2] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step143816 : Forces 13 101 11 [1,7,0,0,9,5,0,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step221831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221832⟩, step221833⟩, True.intro⟩, True.intro⟩, step221834⟩, True.intro⟩, True.intro⟩, step221835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143817 : Forces 13 101 11 [1,7,0,0,9,5,0,3,0,10,4,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step82999 : Forces 13 101 10 [1,7,0,0,9,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step143812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143813⟩, step143814⟩, True.intro⟩, True.intro⟩, step143815⟩, True.intro⟩, step143816⟩, step143817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143818 : Forces 13 101 11 [1,7,0,0,0,5,9,3,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step143819 : Forces 13 101 11 [1,7,10,0,0,5,9,3,0,0,4,2] [] Required := by
  refine collision 1 3 5 8 17 ?_
  decide +kernel

theorem step221836 : Forces 13 101 12 [1,7,0,10,0,5,9,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step221837 : Forces 13 101 12 [1,7,11,10,0,5,9,3,0,0,4,2] [] Required := by
  refine priced 2 [(1,p 0x174c94a0314a)] ?_
  decide +kernel

theorem step385307 : Forces 13 101 14 [1,7,0,10,11,5,9,3,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step385308 : Forces 13 101 14 [1,7,13,10,11,5,9,3,0,0,4,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step385309 : Forces 13 101 14 [1,7,0,10,11,5,9,3,13,0,4,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step385310 : Forces 13 101 14 [1,7,0,10,11,5,9,3,0,13,4,2] [] Required := by
  refine collision 5 8 9 11 17 ?_
  decide +kernel

theorem step315008 : Forces 13 101 13 [1,7,0,10,11,5,9,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step385307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385308⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385309⟩, step385310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221838 : Forces 13 101 12 [1,7,0,10,11,5,9,3,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step315008
  decide +kernel

theorem step221839 : Forces 13 101 12 [1,7,0,10,0,5,9,3,11,0,4,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step221840 : Forces 13 101 12 [1,7,0,10,0,5,9,3,0,11,4,2] [] Required := by
  refine collision 5 8 9 12 17 ?_
  decide +kernel

theorem step143820 : Forces 13 101 11 [1,7,0,10,0,5,9,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221837⟩, True.intro⟩, step221838⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221839⟩, step221840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143821 : Forces 13 101 11 [1,7,0,0,10,5,9,3,0,0,4,2] [] Required := by
  refine priced 9997 [(370,p 0x1964c4a0624e312612929344618830c2),(371,p 0x653252812938d24318818c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step143822 : Forces 13 101 11 [1,7,0,0,0,5,9,3,10,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x64c524629044d2c418820c2),(2,p 0x59218c6)] ?_
  decide +kernel

theorem step143823 : Forces 13 101 11 [1,7,0,0,0,5,9,3,0,10,4,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step83000 : Forces 13 101 10 [1,7,0,0,0,5,9,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step143818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143819⟩, step143820⟩, step143821⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143822⟩, step143823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143824 : Forces 13 101 11 [1,7,0,0,0,5,0,3,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step221841 : Forces 13 101 12 [1,7,10,0,0,5,0,3,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step385311 : Forces 13 101 14 [1,7,10,11,0,5,0,3,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step385312 : Forces 13 101 14 [1,7,10,11,13,5,0,3,9,0,4,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step385313 : Forces 13 101 14 [1,7,10,11,0,5,13,3,9,0,4,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step385314 : Forces 13 101 14 [1,7,10,11,0,5,0,3,9,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step315009 : Forces 13 101 13 [1,7,10,11,0,5,0,3,9,0,4,2] [] Required := by
  refine splitGap ?_ step385311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385312⟩, True.intro⟩, step385313⟩, True.intro⟩, True.intro⟩, step385314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221842 : Forces 13 101 12 [1,7,10,11,0,5,0,3,9,0,4,2] [] Required := by
  refine advance 7 9 ?_ step315009
  decide +kernel

theorem step385315 : Forces 13 101 14 [1,7,10,0,11,5,0,3,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step422766 : Forces 13 101 15 [1,7,10,13,11,5,0,3,9,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step422767 : Forces 13 101 15 [1,7,10,13,11,5,14,3,9,0,4,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step422768 : Forces 13 101 15 [1,7,10,13,11,5,0,3,9,14,4,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step385316 : Forces 13 101 14 [1,7,10,13,11,5,0,3,9,0,4,2] [] Required := by
  refine splitGap ?_ step422766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422767⟩, True.intro⟩, True.intro⟩, step422768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385317 : Forces 13 101 14 [1,7,10,0,11,5,13,3,9,0,4,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step385318 : Forces 13 101 14 [1,7,10,0,11,5,0,3,9,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step315010 : Forces 13 101 13 [1,7,10,0,11,5,0,3,9,0,4,2] [] Required := by
  refine splitGap ?_ step385315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385316⟩, True.intro⟩, True.intro⟩, step385317⟩, True.intro⟩, True.intro⟩, step385318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221843 : Forces 13 101 12 [1,7,10,0,11,5,0,3,9,0,4,2] [] Required := by
  refine advance 7 9 ?_ step315010
  decide +kernel

theorem step385319 : Forces 13 101 14 [1,7,10,0,0,5,11,3,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step385320 : Forces 13 101 14 [1,7,10,13,0,5,11,3,9,0,4,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step385321 : Forces 13 101 14 [1,7,10,0,13,5,11,3,9,0,4,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step385322 : Forces 13 101 14 [1,7,10,0,0,5,11,3,9,13,4,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step315011 : Forces 13 101 13 [1,7,10,0,0,5,11,3,9,0,4,2] [] Required := by
  refine splitGap ?_ step385319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385320⟩, step385321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221844 : Forces 13 101 12 [1,7,10,0,0,5,11,3,9,0,4,2] [] Required := by
  refine advance 7 9 ?_ step315011
  decide +kernel

theorem step221845 : Forces 13 101 12 [1,7,10,0,0,5,0,3,9,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step143825 : Forces 13 101 11 [1,7,10,0,0,5,0,3,9,0,4,2] [] Required := by
  refine splitGap ?_ step221841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step221842⟩, step221843⟩, True.intro⟩, step221844⟩, True.intro⟩, True.intro⟩, step221845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221846 : Forces 13 101 12 [1,7,0,10,0,5,0,3,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step385323 : Forces 13 101 14 [1,7,11,10,0,5,0,3,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step385324 : Forces 13 101 14 [1,7,11,10,13,5,0,3,9,0,4,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step385325 : Forces 13 101 14 [1,7,11,10,0,5,13,3,9,0,4,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step385326 : Forces 13 101 14 [1,7,11,10,0,5,0,3,9,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step315012 : Forces 13 101 13 [1,7,11,10,0,5,0,3,9,0,4,2] [] Required := by
  refine splitGap ?_ step385323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385324⟩, True.intro⟩, step385325⟩, True.intro⟩, True.intro⟩, step385326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221847 : Forces 13 101 12 [1,7,11,10,0,5,0,3,9,0,4,2] [] Required := by
  refine advance 7 9 ?_ step315012
  decide +kernel

theorem step385327 : Forces 13 101 14 [1,7,0,10,11,5,0,3,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step385328 : Forces 13 101 14 [1,7,13,10,11,5,0,3,9,0,4,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step385329 : Forces 13 101 14 [1,7,0,10,11,5,13,3,9,0,4,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step385330 : Forces 13 101 14 [1,7,0,10,11,5,0,3,9,13,4,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step315013 : Forces 13 101 13 [1,7,0,10,11,5,0,3,9,0,4,2] [] Required := by
  refine splitGap ?_ step385327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385328⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385329⟩, True.intro⟩, True.intro⟩, step385330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221848 : Forces 13 101 12 [1,7,0,10,11,5,0,3,9,0,4,2] [] Required := by
  refine advance 7 9 ?_ step315013
  decide +kernel

theorem step385331 : Forces 13 101 14 [1,7,0,10,0,5,11,3,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step385332 : Forces 13 101 14 [1,7,13,10,0,5,11,3,9,0,4,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step385333 : Forces 13 101 14 [1,7,0,10,13,5,11,3,9,0,4,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step385334 : Forces 13 101 14 [1,7,0,10,0,5,11,3,9,13,4,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step315014 : Forces 13 101 13 [1,7,0,10,0,5,11,3,9,0,4,2] [] Required := by
  refine splitGap ?_ step385331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385332⟩, True.intro⟩, step385333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221849 : Forces 13 101 12 [1,7,0,10,0,5,11,3,9,0,4,2] [] Required := by
  refine advance 7 9 ?_ step315014
  decide +kernel

theorem step221850 : Forces 13 101 12 [1,7,0,10,0,5,0,3,9,11,4,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step143826 : Forces 13 101 11 [1,7,0,10,0,5,0,3,9,0,4,2] [] Required := by
  refine splitGap ?_ step221846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221847⟩, True.intro⟩, step221848⟩, True.intro⟩, step221849⟩, True.intro⟩, True.intro⟩, step221850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221851 : Forces 13 101 12 [1,7,0,0,10,5,0,3,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step385335 : Forces 13 101 14 [1,7,11,0,10,5,0,3,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step422769 : Forces 13 101 15 [1,7,11,13,10,5,0,3,9,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step422770 : Forces 13 101 15 [1,7,11,13,10,5,14,3,9,0,4,2] [] Required := by
  refine collision 1 4 5 9 31 ?_
  decide +kernel

theorem step422771 : Forces 13 101 15 [1,7,11,13,10,5,0,3,9,14,4,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step385336 : Forces 13 101 14 [1,7,11,13,10,5,0,3,9,0,4,2] [] Required := by
  refine splitGap ?_ step422769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422770⟩, True.intro⟩, True.intro⟩, step422771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385337 : Forces 13 101 14 [1,7,11,0,10,5,13,3,9,0,4,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step385338 : Forces 13 101 14 [1,7,11,0,10,5,0,3,9,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step315015 : Forces 13 101 13 [1,7,11,0,10,5,0,3,9,0,4,2] [] Required := by
  refine splitGap ?_ step385335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385336⟩, True.intro⟩, True.intro⟩, step385337⟩, True.intro⟩, True.intro⟩, step385338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221852 : Forces 13 101 12 [1,7,11,0,10,5,0,3,9,0,4,2] [] Required := by
  refine advance 7 9 ?_ step315015
  decide +kernel

theorem step385339 : Forces 13 101 14 [1,7,0,11,10,5,0,3,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step385340 : Forces 13 101 14 [1,7,13,11,10,5,0,3,9,0,4,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step385341 : Forces 13 101 14 [1,7,0,11,10,5,13,3,9,0,4,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step385342 : Forces 13 101 14 [1,7,0,11,10,5,0,3,9,13,4,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step315016 : Forces 13 101 13 [1,7,0,11,10,5,0,3,9,0,4,2] [] Required := by
  refine splitGap ?_ step385339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385340⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385341⟩, True.intro⟩, True.intro⟩, step385342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221853 : Forces 13 101 12 [1,7,0,11,10,5,0,3,9,0,4,2] [] Required := by
  refine advance 7 9 ?_ step315016
  decide +kernel

theorem step221854 : Forces 13 101 12 [1,7,0,0,10,5,11,3,9,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a40d2c418820c2),(2,p 0x1218c6)] ?_
  decide +kernel

theorem step221855 : Forces 13 101 12 [1,7,0,0,10,5,0,3,9,11,4,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step143827 : Forces 13 101 11 [1,7,0,0,10,5,0,3,9,0,4,2] [] Required := by
  refine splitGap ?_ step221851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221852⟩, step221853⟩, True.intro⟩, True.intro⟩, step221854⟩, True.intro⟩, True.intro⟩, step221855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143828 : Forces 13 101 11 [1,7,0,0,0,5,10,3,9,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x64c524629044d2c418820c2),(2,p 0x59218c6)] ?_
  decide +kernel

theorem step143829 : Forces 13 101 11 [1,7,0,0,0,5,0,3,9,10,4,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step83001 : Forces 13 101 10 [1,7,0,0,0,5,0,3,9,0,4,2] [] Required := by
  refine splitGap ?_ step143824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143825⟩, step143826⟩, step143827⟩, True.intro⟩, step143828⟩, True.intro⟩, True.intro⟩, step143829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143830 : Forces 13 101 11 [1,7,0,0,0,5,0,3,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step221856 : Forces 13 101 12 [1,7,10,0,0,5,0,3,0,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step315017 : Forces 13 101 13 [1,7,10,11,0,5,0,3,0,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step315018 : Forces 13 101 13 [1,7,10,11,12,5,0,3,0,9,4,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step315019 : Forces 13 101 13 [1,7,10,11,0,5,12,3,0,9,4,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step315020 : Forces 13 101 13 [1,7,10,11,0,5,0,3,12,9,4,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step221857 : Forces 13 101 12 [1,7,10,11,0,5,0,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step315017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315018⟩, True.intro⟩, step315019⟩, True.intro⟩, step315020⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315021 : Forces 13 101 13 [1,7,10,0,11,5,0,3,0,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step422772 : Forces 13 101 15 [1,7,10,12,11,5,0,3,0,9,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step422773 : Forces 13 101 15 [1,7,10,12,11,5,14,3,0,9,4,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step422774 : Forces 13 101 15 [1,7,10,12,11,5,0,3,14,9,4,2] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step385343 : Forces 13 101 14 [1,7,10,12,11,5,0,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step422772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422773⟩, True.intro⟩, step422774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315022 : Forces 13 101 13 [1,7,10,12,11,5,0,3,0,9,4,2] [] Required := by
  refine advance 9 11 ?_ step385343
  decide +kernel

theorem step315023 : Forces 13 101 13 [1,7,10,0,11,5,12,3,0,9,4,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step315024 : Forces 13 101 13 [1,7,10,0,11,5,0,3,12,9,4,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step221858 : Forces 13 101 12 [1,7,10,0,11,5,0,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step315021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step315022⟩, True.intro⟩, True.intro⟩, step315023⟩, True.intro⟩, step315024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221859 : Forces 13 101 12 [1,7,10,0,0,5,11,3,0,9,4,2] [] Required := by
  refine priced 10004 [(417,p 0x64c4a0624e29262288a41852082902),(2083,p 0x132528162108),(3333,p 0x162108)] ?_
  decide +kernel

theorem step221860 : Forces 13 101 12 [1,7,10,0,0,5,0,3,11,9,4,2] [] Required := by
  refine priced 10000 [(1111,p 0x1320e61e58841842082102),(1111,p 0x111ce61a2108),(3334,p 0x162108)] ?_
  decide +kernel

theorem step143831 : Forces 13 101 11 [1,7,10,0,0,5,0,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step221856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step221857⟩, step221858⟩, True.intro⟩, step221859⟩, True.intro⟩, step221860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221861 : Forces 13 101 12 [1,7,0,10,0,5,0,3,0,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step315025 : Forces 13 101 13 [1,7,11,10,0,5,0,3,0,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step422775 : Forces 13 101 15 [1,7,11,10,12,5,0,3,0,9,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step422776 : Forces 13 101 15 [1,7,11,10,12,5,14,3,0,9,4,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step422777 : Forces 13 101 15 [1,7,11,10,12,5,0,3,14,9,4,2] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step385344 : Forces 13 101 14 [1,7,11,10,12,5,0,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step422775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422776⟩, True.intro⟩, step422777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315026 : Forces 13 101 13 [1,7,11,10,12,5,0,3,0,9,4,2] [] Required := by
  refine advance 9 11 ?_ step385344
  decide +kernel

theorem step315027 : Forces 13 101 13 [1,7,11,10,0,5,12,3,0,9,4,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step315028 : Forces 13 101 13 [1,7,11,10,0,5,0,3,12,9,4,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step221862 : Forces 13 101 12 [1,7,11,10,0,5,0,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step315025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315026⟩, True.intro⟩, step315027⟩, True.intro⟩, step315028⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315029 : Forces 13 101 13 [1,7,0,10,11,5,0,3,0,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step422778 : Forces 13 101 15 [1,7,12,10,11,5,0,3,0,9,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step422779 : Forces 13 101 15 [1,7,12,10,11,5,14,3,0,9,4,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step422780 : Forces 13 101 15 [1,7,12,10,11,5,0,3,14,9,4,2] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step385345 : Forces 13 101 14 [1,7,12,10,11,5,0,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step422778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422779⟩, True.intro⟩, step422780⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315030 : Forces 13 101 13 [1,7,12,10,11,5,0,3,0,9,4,2] [] Required := by
  refine advance 9 11 ?_ step385345
  decide +kernel

theorem step315031 : Forces 13 101 13 [1,7,0,10,11,5,12,3,0,9,4,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step315032 : Forces 13 101 13 [1,7,0,10,11,5,0,3,12,9,4,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step221863 : Forces 13 101 12 [1,7,0,10,11,5,0,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step315029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315030⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315031⟩, True.intro⟩, step315032⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315033 : Forces 13 101 13 [1,7,0,10,0,5,11,3,0,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step315034 : Forces 13 101 13 [1,7,12,10,0,5,11,3,0,9,4,2] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step315035 : Forces 13 101 13 [1,7,0,10,12,5,11,3,0,9,4,2] [] Required := by
  refine priced 2 [(2,p 0x94a418c6)] ?_
  decide +kernel

theorem step315036 : Forces 13 101 13 [1,7,0,10,0,5,11,3,12,9,4,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step221864 : Forces 13 101 12 [1,7,0,10,0,5,11,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step315033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315034⟩, True.intro⟩, step315035⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221865 : Forces 13 101 12 [1,7,0,10,0,5,0,3,11,9,4,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step143832 : Forces 13 101 11 [1,7,0,10,0,5,0,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step221861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221862⟩, True.intro⟩, step221863⟩, True.intro⟩, step221864⟩, True.intro⟩, step221865⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143833 : Forces 13 101 11 [1,7,0,0,10,5,0,3,0,9,4,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step143834 : Forces 13 101 11 [1,7,0,0,0,5,10,3,0,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step143835 : Forces 13 101 11 [1,7,0,0,0,5,0,3,10,9,4,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step83002 : Forces 13 101 10 [1,7,0,0,0,5,0,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step143830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143831⟩, step143832⟩, step143833⟩, True.intro⟩, step143834⟩, True.intro⟩, step143835⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39841 : Forces 13 101 9 [1,7,0,0,0,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step82996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82997⟩, step82998⟩, step82999⟩, True.intro⟩, step83000⟩, True.intro⟩, step83001⟩, step83002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17973 : Forces 13 101 8 [1,7,0,0,0,5,0,3,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step39841
  decide +kernel

end Pure13L101
