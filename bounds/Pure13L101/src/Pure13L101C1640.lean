import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42757 : Forces 13 101 9 [1,0,0,0,0,4,0,7,6,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904c939889e5962882),(1,p 0x3262924c839879a4922082),(1,p 0x629444739869638e1882)] ?_
  decide +kernel

theorem step151052 : Forces 13 101 11 [1,8,0,0,0,4,0,7,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step230700 : Forces 13 101 12 [1,8,10,0,0,4,0,7,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step324921 : Forces 13 101 13 [1,8,10,11,0,4,0,7,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step426835 : Forces 13 101 15 [1,8,10,11,12,4,0,7,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step426836 : Forces 13 101 15 [1,8,10,11,12,4,14,7,6,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step426837 : Forces 13 101 15 [1,8,10,11,12,4,0,7,6,14,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step391653 : Forces 13 101 14 [1,8,10,11,12,4,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step426835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426836⟩, True.intro⟩, True.intro⟩, step426837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324922 : Forces 13 101 13 [1,8,10,11,12,4,0,7,6,0,3,2] [] Required := by
  refine advance 7 9 ?_ step391653
  decide +kernel

theorem step324923 : Forces 13 101 13 [1,8,10,11,0,4,12,7,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step324924 : Forces 13 101 13 [1,8,10,11,0,4,0,7,6,12,3,2] [] Required := by
  refine collision 2 4 8 11 21 ?_
  decide +kernel

theorem step230701 : Forces 13 101 12 [1,8,10,11,0,4,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step324921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324922⟩, True.intro⟩, step324923⟩, True.intro⟩, True.intro⟩, step324924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324925 : Forces 13 101 13 [1,8,10,0,11,4,0,7,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step426838 : Forces 13 101 15 [1,8,10,12,11,4,0,7,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step426839 : Forces 13 101 15 [1,8,10,12,11,4,14,7,6,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step426840 : Forces 13 101 15 [1,8,10,12,11,4,0,7,6,14,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step391654 : Forces 13 101 14 [1,8,10,12,11,4,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step426838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426839⟩, True.intro⟩, True.intro⟩, step426840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324926 : Forces 13 101 13 [1,8,10,12,11,4,0,7,6,0,3,2] [] Required := by
  refine advance 7 9 ?_ step391654
  decide +kernel

theorem step324927 : Forces 13 101 13 [1,8,10,0,11,4,12,7,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step324928 : Forces 13 101 13 [1,8,10,0,11,4,0,7,6,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step230702 : Forces 13 101 12 [1,8,10,0,11,4,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step324925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324926⟩, True.intro⟩, True.intro⟩, step324927⟩, True.intro⟩, True.intro⟩, step324928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230703 : Forces 13 101 12 [1,8,10,0,0,4,11,7,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step230704 : Forces 13 101 12 [1,8,10,0,0,4,0,7,6,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62278a41852082902),(1,p 0x1320e61e68841842082102),(1,p 0x111ce61a2908)] ?_
  decide +kernel

theorem step151053 : Forces 13 101 11 [1,8,10,0,0,4,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step230700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step230701⟩, step230702⟩, True.intro⟩, step230703⟩, True.intro⟩, True.intro⟩, step230704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230705 : Forces 13 101 12 [1,8,0,10,0,4,0,7,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step324929 : Forces 13 101 13 [1,8,11,10,0,4,0,7,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step426841 : Forces 13 101 15 [1,8,11,10,12,4,0,7,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step426842 : Forces 13 101 15 [1,8,11,10,12,4,14,7,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step426843 : Forces 13 101 15 [1,8,11,10,12,4,0,7,6,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step391655 : Forces 13 101 14 [1,8,11,10,12,4,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step426841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426842⟩, True.intro⟩, True.intro⟩, step426843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324930 : Forces 13 101 13 [1,8,11,10,12,4,0,7,6,0,3,2] [] Required := by
  refine advance 7 9 ?_ step391655
  decide +kernel

theorem step324931 : Forces 13 101 13 [1,8,11,10,0,4,12,7,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step324932 : Forces 13 101 13 [1,8,11,10,0,4,0,7,6,12,3,2] [] Required := by
  refine collision 2 4 8 11 21 ?_
  decide +kernel

theorem step230706 : Forces 13 101 12 [1,8,11,10,0,4,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step324929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324930⟩, True.intro⟩, step324931⟩, True.intro⟩, True.intro⟩, step324932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324933 : Forces 13 101 13 [1,8,0,10,11,4,0,7,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step324934 : Forces 13 101 13 [1,8,12,10,11,4,0,7,6,0,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step324935 : Forces 13 101 13 [1,8,0,10,11,4,12,7,6,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step324936 : Forces 13 101 13 [1,8,0,10,11,4,0,7,6,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step230707 : Forces 13 101 12 [1,8,0,10,11,4,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step324933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324934⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324935⟩, True.intro⟩, True.intro⟩, step324936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324937 : Forces 13 101 13 [1,8,0,10,0,4,11,7,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step324938 : Forces 13 101 13 [1,8,12,10,0,4,11,7,6,0,3,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step324939 : Forces 13 101 13 [1,8,0,10,12,4,11,7,6,0,3,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step324940 : Forces 13 101 13 [1,8,0,10,0,4,11,7,6,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step230708 : Forces 13 101 12 [1,8,0,10,0,4,11,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step324937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324938⟩, True.intro⟩, step324939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230709 : Forces 13 101 12 [1,8,0,10,0,4,0,7,6,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step151054 : Forces 13 101 11 [1,8,0,10,0,4,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step230705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230706⟩, True.intro⟩, step230707⟩, True.intro⟩, step230708⟩, True.intro⟩, True.intro⟩, step230709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230710 : Forces 13 101 12 [1,8,0,0,10,4,0,7,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step324941 : Forces 13 101 13 [1,8,11,0,10,4,0,7,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step442430 : Forces 13 101 16 [1,8,11,12,10,4,0,7,6,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step442431 : Forces 13 101 16 [1,8,11,12,10,4,15,7,6,0,3,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step442432 : Forces 13 101 16 [1,8,11,12,10,4,0,7,6,15,3,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step426844 : Forces 13 101 15 [1,8,11,12,10,4,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step442430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442431⟩, True.intro⟩, True.intro⟩, step442432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391656 : Forces 13 101 14 [1,8,11,12,10,4,0,7,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step426844
  decide +kernel

theorem step324942 : Forces 13 101 13 [1,8,11,12,10,4,0,7,6,0,3,2] [] Required := by
  refine advance 7 9 ?_ step391656
  decide +kernel

theorem step324943 : Forces 13 101 13 [1,8,11,0,10,4,12,7,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step324944 : Forces 13 101 13 [1,8,11,0,10,4,0,7,6,12,3,2] [] Required := by
  refine priced 10 [(1,p 0x2641cc1ce51a2106),(2,p 0x3c73983108)] ?_
  decide +kernel

theorem step230711 : Forces 13 101 12 [1,8,11,0,10,4,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step324941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324942⟩, True.intro⟩, True.intro⟩, step324943⟩, True.intro⟩, True.intro⟩, step324944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324945 : Forces 13 101 13 [1,8,0,11,10,4,0,7,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step324946 : Forces 13 101 13 [1,8,12,11,10,4,0,7,6,0,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step324947 : Forces 13 101 13 [1,8,0,11,10,4,12,7,6,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step324948 : Forces 13 101 13 [1,8,0,11,10,4,0,7,6,12,3,2] [] Required := by
  refine collision 3 5 8 11 21 ?_
  decide +kernel

theorem step230712 : Forces 13 101 12 [1,8,0,11,10,4,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step324945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324946⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324947⟩, True.intro⟩, True.intro⟩, step324948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324949 : Forces 13 101 13 [1,8,0,0,10,4,11,7,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step448672 : Forces 13 101 17 [1,8,12,0,10,4,11,7,6,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448673 : Forces 13 101 17 [1,8,12,16,10,4,11,7,6,0,3,2] [] Required := by
  refine collision 2 4 5 9 28 ?_
  decide +kernel

theorem step448674 : Forces 13 101 17 [1,8,12,0,10,4,11,7,6,16,3,2] [] Required := by
  refine collision 0 3 9 12 21 ?_
  decide +kernel

theorem step442433 : Forces 13 101 16 [1,8,12,0,10,4,11,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step448672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426845 : Forces 13 101 15 [1,8,12,0,10,4,11,7,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step442433
  decide +kernel

theorem step391657 : Forces 13 101 14 [1,8,12,0,10,4,11,7,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step426845
  decide +kernel

theorem step324950 : Forces 13 101 13 [1,8,12,0,10,4,11,7,6,0,3,2] [] Required := by
  refine advance 7 9 ?_ step391657
  decide +kernel

theorem step324951 : Forces 13 101 13 [1,8,0,12,10,4,11,7,6,0,3,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step324952 : Forces 13 101 13 [1,8,0,0,10,4,11,7,6,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step230713 : Forces 13 101 12 [1,8,0,0,10,4,11,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step324949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324950⟩, step324951⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230714 : Forces 13 101 12 [1,8,0,0,10,4,0,7,6,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step151055 : Forces 13 101 11 [1,8,0,0,10,4,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step230710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230711⟩, step230712⟩, True.intro⟩, True.intro⟩, step230713⟩, True.intro⟩, True.intro⟩, step230714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230715 : Forces 13 101 12 [1,8,0,0,0,4,10,7,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step324953 : Forces 13 101 13 [1,8,11,0,0,4,10,7,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step324954 : Forces 13 101 13 [1,8,11,12,0,4,10,7,6,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step442434 : Forces 13 101 16 [1,8,11,0,12,4,10,7,6,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step442435 : Forces 13 101 16 [1,8,11,15,12,4,10,7,6,0,3,2] [] Required := by
  refine collision 3 5 5 9 27 ?_
  decide +kernel

theorem step442436 : Forces 13 101 16 [1,8,11,0,12,4,10,7,6,15,3,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step426846 : Forces 13 101 15 [1,8,11,0,12,4,10,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step442434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442435⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391658 : Forces 13 101 14 [1,8,11,0,12,4,10,7,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step426846
  decide +kernel

theorem step324955 : Forces 13 101 13 [1,8,11,0,12,4,10,7,6,0,3,2] [] Required := by
  refine advance 7 9 ?_ step391658
  decide +kernel

theorem step324956 : Forces 13 101 13 [1,8,11,0,0,4,10,7,6,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step230716 : Forces 13 101 12 [1,8,11,0,0,4,10,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step324953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324954⟩, step324955⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324957 : Forces 13 101 13 [1,8,0,11,0,4,10,7,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step324958 : Forces 13 101 13 [1,8,12,11,0,4,10,7,6,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step324959 : Forces 13 101 13 [1,8,0,11,12,4,10,7,6,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step324960 : Forces 13 101 13 [1,8,0,11,0,4,10,7,6,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step230717 : Forces 13 101 12 [1,8,0,11,0,4,10,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step324957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324958⟩, True.intro⟩, step324959⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230718 : Forces 13 101 12 [1,8,0,0,11,4,10,7,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a40d2c418820c2),(2,p 0x1218c6)] ?_
  decide +kernel

theorem step230719 : Forces 13 101 12 [1,8,0,0,0,4,10,7,6,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step151056 : Forces 13 101 11 [1,8,0,0,0,4,10,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step230715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230716⟩, step230717⟩, step230718⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151057 : Forces 13 101 11 [1,8,0,0,0,4,0,7,6,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step88693 : Forces 13 101 10 [1,8,0,0,0,4,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step151052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151053⟩, step151054⟩, step151055⟩, True.intro⟩, step151056⟩, True.intro⟩, True.intro⟩, step151057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42758 : Forces 13 101 9 [1,8,0,0,0,4,0,7,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step88693
  decide +kernel

theorem step88694 : Forces 13 101 10 [1,0,8,0,0,4,0,7,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step230720 : Forces 13 101 12 [1,9,8,0,0,4,0,7,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step324961 : Forces 13 101 13 [1,9,8,11,0,4,0,7,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step426847 : Forces 13 101 15 [1,9,8,11,12,4,0,7,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step426848 : Forces 13 101 15 [1,9,8,11,12,4,14,7,6,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step426849 : Forces 13 101 15 [1,9,8,11,12,4,0,7,6,14,3,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step391659 : Forces 13 101 14 [1,9,8,11,12,4,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step426847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426848⟩, True.intro⟩, True.intro⟩, step426849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324962 : Forces 13 101 13 [1,9,8,11,12,4,0,7,6,0,3,2] [] Required := by
  refine advance 7 9 ?_ step391659
  decide +kernel

theorem step324963 : Forces 13 101 13 [1,9,8,11,0,4,12,7,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step324964 : Forces 13 101 13 [1,9,8,11,0,4,0,7,6,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step230721 : Forces 13 101 12 [1,9,8,11,0,4,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step324961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324962⟩, True.intro⟩, step324963⟩, True.intro⟩, True.intro⟩, step324964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324965 : Forces 13 101 13 [1,9,8,0,11,4,0,7,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step426850 : Forces 13 101 15 [1,9,8,12,11,4,0,7,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step426851 : Forces 13 101 15 [1,9,8,12,11,4,14,7,6,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step426852 : Forces 13 101 15 [1,9,8,12,11,4,0,7,6,14,3,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step391660 : Forces 13 101 14 [1,9,8,12,11,4,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step426850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426851⟩, True.intro⟩, True.intro⟩, step426852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324966 : Forces 13 101 13 [1,9,8,12,11,4,0,7,6,0,3,2] [] Required := by
  refine advance 7 9 ?_ step391660
  decide +kernel

theorem step426853 : Forces 13 101 15 [1,9,8,0,11,4,12,7,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step426854 : Forces 13 101 15 [1,9,8,14,11,4,12,7,6,0,3,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step426855 : Forces 13 101 15 [1,9,8,0,11,4,12,7,6,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step391661 : Forces 13 101 14 [1,9,8,0,11,4,12,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step426853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324967 : Forces 13 101 13 [1,9,8,0,11,4,12,7,6,0,3,2] [] Required := by
  refine advance 7 9 ?_ step391661
  decide +kernel

theorem step324968 : Forces 13 101 13 [1,9,8,0,11,4,0,7,6,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step230722 : Forces 13 101 12 [1,9,8,0,11,4,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step324965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324966⟩, True.intro⟩, True.intro⟩, step324967⟩, True.intro⟩, True.intro⟩, step324968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230723 : Forces 13 101 12 [1,9,8,0,0,4,11,7,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step230724 : Forces 13 101 12 [1,9,8,0,0,4,0,7,6,11,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step151058 : Forces 13 101 11 [1,9,8,0,0,4,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step230720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step230721⟩, step230722⟩, True.intro⟩, step230723⟩, True.intro⟩, True.intro⟩, step230724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88695 : Forces 13 101 10 [1,9,8,0,0,4,0,7,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151058
  decide +kernel

theorem step151059 : Forces 13 101 11 [1,0,8,9,0,4,0,7,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step324969 : Forces 13 101 13 [1,10,8,9,0,4,0,7,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step324970 : Forces 13 101 13 [1,10,8,9,12,4,0,7,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step324971 : Forces 13 101 13 [1,10,8,9,0,4,12,7,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step324972 : Forces 13 101 13 [1,10,8,9,0,4,0,7,6,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step230725 : Forces 13 101 12 [1,10,8,9,0,4,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step324969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324970⟩, True.intro⟩, step324971⟩, True.intro⟩, True.intro⟩, step324972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151060 : Forces 13 101 11 [1,10,8,9,0,4,0,7,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step230725
  decide +kernel

theorem step151061 : Forces 13 101 11 [1,0,8,9,10,4,0,7,6,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0x64c52462904c939841ca1ce4162882),(666,p 0x1931492641cc1ce5122082)] ?_
  decide +kernel

theorem step151062 : Forces 13 101 11 [1,0,8,9,0,4,10,7,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step151063 : Forces 13 101 11 [1,0,8,9,0,4,0,7,6,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step88696 : Forces 13 101 10 [1,0,8,9,0,4,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step151059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151060⟩, True.intro⟩, True.intro⟩, step151061⟩, True.intro⟩, step151062⟩, True.intro⟩, True.intro⟩, step151063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88697 : Forces 13 101 10 [1,0,8,0,9,4,0,7,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step88698 : Forces 13 101 10 [1,0,8,0,0,4,9,7,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step88699 : Forces 13 101 10 [1,0,8,0,0,4,0,7,6,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step42759 : Forces 13 101 9 [1,0,8,0,0,4,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step88694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88695⟩, True.intro⟩, step88696⟩, step88697⟩, True.intro⟩, step88698⟩, True.intro⟩, True.intro⟩, step88699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88700 : Forces 13 101 10 [1,0,0,8,0,4,0,7,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step230726 : Forces 13 101 12 [1,9,0,8,0,4,0,7,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step324973 : Forces 13 101 13 [1,9,11,8,0,4,0,7,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step324974 : Forces 13 101 13 [1,9,11,8,12,4,0,7,6,0,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step324975 : Forces 13 101 13 [1,9,11,8,0,4,12,7,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step324976 : Forces 13 101 13 [1,9,11,8,0,4,0,7,6,12,3,2] [] Required := by
  refine collision 0 3 8 11 21 ?_
  decide +kernel

theorem step230727 : Forces 13 101 12 [1,9,11,8,0,4,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step324973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324974⟩, True.intro⟩, step324975⟩, True.intro⟩, True.intro⟩, step324976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230728 : Forces 13 101 12 [1,9,0,8,11,4,0,7,6,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730839439c834518828c2),(555,p 0xc98a48c520992730839439c834418820c2)] ?_
  decide +kernel

theorem step324977 : Forces 13 101 13 [1,9,0,8,0,4,11,7,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step324978 : Forces 13 101 13 [1,9,12,8,0,4,11,7,6,0,3,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step324979 : Forces 13 101 13 [1,9,0,8,12,4,11,7,6,0,3,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step324980 : Forces 13 101 13 [1,9,0,8,0,4,11,7,6,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step230729 : Forces 13 101 12 [1,9,0,8,0,4,11,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step324977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324978⟩, True.intro⟩, step324979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230730 : Forces 13 101 12 [1,9,0,8,0,4,0,7,6,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step151064 : Forces 13 101 11 [1,9,0,8,0,4,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step230726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230727⟩, True.intro⟩, step230728⟩, True.intro⟩, step230729⟩, True.intro⟩, True.intro⟩, step230730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88701 : Forces 13 101 10 [1,9,0,8,0,4,0,7,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151064
  decide +kernel

theorem step151065 : Forces 13 101 11 [1,0,9,8,0,4,0,7,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step324981 : Forces 13 101 13 [1,10,9,8,0,4,0,7,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step324982 : Forces 13 101 13 [1,10,9,8,12,4,0,7,6,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step324983 : Forces 13 101 13 [1,10,9,8,0,4,12,7,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step324984 : Forces 13 101 13 [1,10,9,8,0,4,0,7,6,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step230731 : Forces 13 101 12 [1,10,9,8,0,4,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step324981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324982⟩, True.intro⟩, step324983⟩, True.intro⟩, True.intro⟩, step324984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151066 : Forces 13 101 11 [1,10,9,8,0,4,0,7,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step230731
  decide +kernel

theorem step151067 : Forces 13 101 11 [1,0,9,8,10,4,0,7,6,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0x64c52462904c939841ca1ce4162882),(666,p 0x1931492641cc1ce5122082)] ?_
  decide +kernel

theorem step151068 : Forces 13 101 11 [1,0,9,8,0,4,10,7,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step151069 : Forces 13 101 11 [1,0,9,8,0,4,0,7,6,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step88702 : Forces 13 101 10 [1,0,9,8,0,4,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step151065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151066⟩, True.intro⟩, True.intro⟩, step151067⟩, True.intro⟩, step151068⟩, True.intro⟩, True.intro⟩, step151069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88703 : Forces 13 101 10 [1,0,0,8,9,4,0,7,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step88704 : Forces 13 101 10 [1,0,0,8,0,4,9,7,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step88705 : Forces 13 101 10 [1,0,0,8,0,4,0,7,6,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step42760 : Forces 13 101 9 [1,0,0,8,0,4,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step88700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88701⟩, step88702⟩, True.intro⟩, step88703⟩, True.intro⟩, step88704⟩, True.intro⟩, True.intro⟩, step88705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88706 : Forces 13 101 10 [1,0,0,0,8,4,0,7,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc20e51e5962882),(1,p 0x1931492641cc1ce51a4922082),(1,p 0x18a5111ce61638e1882)] ?_
  decide +kernel

theorem step230732 : Forces 13 101 12 [1,9,0,0,8,4,0,7,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step426856 : Forces 13 101 15 [1,9,11,0,8,4,0,7,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step442437 : Forces 13 101 16 [1,9,11,14,8,4,0,7,6,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step442438 : Forces 13 101 16 [1,9,11,14,8,4,15,7,6,0,3,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step442439 : Forces 13 101 16 [1,9,11,14,8,4,0,7,6,15,3,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step426857 : Forces 13 101 15 [1,9,11,14,8,4,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step442437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442438⟩, True.intro⟩, True.intro⟩, step442439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426858 : Forces 13 101 15 [1,9,11,0,8,4,14,7,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step426859 : Forces 13 101 15 [1,9,11,0,8,4,0,7,6,14,3,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step391662 : Forces 13 101 14 [1,9,11,0,8,4,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step426856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426857⟩, True.intro⟩, True.intro⟩, step426858⟩, True.intro⟩, True.intro⟩, step426859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324985 : Forces 13 101 13 [1,9,11,0,8,4,0,7,6,0,3,2] [] Required := by
  refine advance 7 9 ?_ step391662
  decide +kernel

theorem step230733 : Forces 13 101 12 [1,9,11,0,8,4,0,7,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step324985
  decide +kernel

theorem step230734 : Forces 13 101 12 [1,9,0,11,8,4,0,7,6,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730839439c834518828c2),(555,p 0xc98a48c520992730839439c834418820c2)] ?_
  decide +kernel

theorem step230735 : Forces 13 101 12 [1,9,0,0,8,4,11,7,6,0,3,2] [] Required := by
  refine priced 8 [(1,p 0x19314916a40d24318818c2),(4,p 0x1218c6)] ?_
  decide +kernel

theorem step230736 : Forces 13 101 12 [1,9,0,0,8,4,0,7,6,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step151070 : Forces 13 101 11 [1,9,0,0,8,4,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step230732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230733⟩, step230734⟩, True.intro⟩, True.intro⟩, step230735⟩, True.intro⟩, True.intro⟩, step230736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88707 : Forces 13 101 10 [1,9,0,0,8,4,0,7,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151070
  decide +kernel

theorem step88708 : Forces 13 101 10 [1,0,9,0,8,4,0,7,6,0,3,2] [] Required := by
  refine priced 10000 [(139,p 0x19314918a41324e612728f18831a3082),(417,p 0x19314918a41324e612728f1883122082),(555,p 0x19314918a41324e610728d1883122082)] ?_
  decide +kernel

theorem step88709 : Forces 13 101 10 [1,0,0,9,8,4,0,7,6,0,3,2] [] Required := by
  refine priced 10008 [(119,p 0x19314918a41930e614728939079a3082),(830,p 0x19314918a41324e61072873906962882),(158,p 0xc94a48739c38a1082)] ?_
  decide +kernel

theorem step88710 : Forces 13 101 10 [1,0,0,0,8,4,9,7,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step88711 : Forces 13 101 10 [1,0,0,0,8,4,0,7,6,9,3,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step42761 : Forces 13 101 9 [1,0,0,0,8,4,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step88706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88707⟩, step88708⟩, step88709⟩, True.intro⟩, True.intro⟩, step88710⟩, True.intro⟩, True.intro⟩, step88711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42762 : Forces 13 101 9 [1,0,0,0,0,4,8,7,6,0,3,2] [] Required := by
  refine priced 10003 [(143,p 0x326292314818a38c5189a679a3082),(1000,p 0xc98a48a52089a4922082),(143,p 0x64c52479a4922082),(857,p 0x59238a1082)] ?_
  decide +kernel

theorem step42763 : Forces 13 101 9 [1,0,0,0,0,4,0,7,6,8,3,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step19234 : Forces 13 101 8 [1,0,0,0,0,4,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step42757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42758⟩, step42759⟩, step42760⟩, step42761⟩, True.intro⟩, step42762⟩, True.intro⟩, True.intro⟩, step42763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19235 : Forces 13 101 8 [1,0,0,0,0,4,0,0,6,7,3,2] [] Required := by
  refine priced 10000 [(357,p 0x1954939889e6922082),(119,p 0x134c839879a4922082),(238,p 0x1344739879a48e1882),(1429,p 0x1344739869638e1882),(238,p 0x133c739869638a1082)] ?_
  decide +kernel

end Pure13L101
