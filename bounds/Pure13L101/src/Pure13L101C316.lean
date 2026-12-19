import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step109989 : Forces 13 101 11 [1,5,0,9,0,2,0,0,8,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step176887 : Forces 13 101 12 [1,5,10,9,0,2,0,0,8,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step176888 : Forces 13 101 12 [1,5,10,9,11,2,0,0,8,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step264792 : Forces 13 101 13 [1,5,10,9,0,2,11,0,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step264793 : Forces 13 101 13 [1,5,10,9,12,2,11,0,8,0,3,4] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step264794 : Forces 13 101 13 [1,5,10,9,0,2,11,12,8,0,3,4] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step264795 : Forces 13 101 13 [1,5,10,9,0,2,11,0,8,12,3,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step176889 : Forces 13 101 12 [1,5,10,9,0,2,11,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step264792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264793⟩, True.intro⟩, True.intro⟩, step264794⟩, True.intro⟩, step264795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176890 : Forces 13 101 12 [1,5,10,9,0,2,0,11,8,0,3,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step176891 : Forces 13 101 12 [1,5,10,9,0,2,0,0,8,11,3,4] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step109990 : Forces 13 101 11 [1,5,10,9,0,2,0,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step176887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176888⟩, True.intro⟩, step176889⟩, step176890⟩, True.intro⟩, step176891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176892 : Forces 13 101 12 [1,5,0,9,10,2,0,0,8,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step176893 : Forces 13 101 12 [1,5,11,9,10,2,0,0,8,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step406753 : Forces 13 101 15 [1,5,0,9,10,2,11,0,8,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step406754 : Forces 13 101 15 [1,5,14,9,10,2,11,0,8,0,3,4] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step433330 : Forces 13 101 16 [1,5,0,9,10,2,11,14,8,0,3,4] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step433331 : Forces 13 101 16 [1,5,15,9,10,2,11,14,8,0,3,4] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step433332 : Forces 13 101 16 [1,5,0,9,10,2,11,14,8,15,3,4] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step406755 : Forces 13 101 15 [1,5,0,9,10,2,11,14,8,0,3,4] [] Required := by
  refine splitGap ?_ step433330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406756 : Forces 13 101 15 [1,5,0,9,10,2,11,0,8,14,3,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step354756 : Forces 13 101 14 [1,5,0,9,10,2,11,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step406753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406754⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406755⟩, True.intro⟩, step406756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264796 : Forces 13 101 13 [1,5,0,9,10,2,11,0,8,0,3,4] [] Required := by
  refine advance 5 7 ?_ step354756
  decide +kernel

theorem step176894 : Forces 13 101 12 [1,5,0,9,10,2,11,0,8,0,3,4] [] Required := by
  refine advance 4 6 ?_ step264796
  decide +kernel

theorem step176895 : Forces 13 101 12 [1,5,0,9,10,2,0,11,8,0,3,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step176896 : Forces 13 101 12 [1,5,0,9,10,2,0,0,8,11,3,4] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step109991 : Forces 13 101 11 [1,5,0,9,10,2,0,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step176892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176893⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176894⟩, step176895⟩, True.intro⟩, step176896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176897 : Forces 13 101 12 [1,5,0,9,0,2,10,0,8,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step354757 : Forces 13 101 14 [1,5,11,9,0,2,10,0,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step354758 : Forces 13 101 14 [1,5,11,9,13,2,10,0,8,0,3,4] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step354759 : Forces 13 101 14 [1,5,11,9,0,2,10,13,8,0,3,4] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step354760 : Forces 13 101 14 [1,5,11,9,0,2,10,0,8,13,3,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step264797 : Forces 13 101 13 [1,5,11,9,0,2,10,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step354757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354758⟩, True.intro⟩, True.intro⟩, step354759⟩, True.intro⟩, step354760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176898 : Forces 13 101 12 [1,5,11,9,0,2,10,0,8,0,3,4] [] Required := by
  refine advance 5 7 ?_ step264797
  decide +kernel

theorem step406757 : Forces 13 101 15 [1,5,0,9,11,2,10,0,8,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step406758 : Forces 13 101 15 [1,5,14,9,11,2,10,0,8,0,3,4] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step406759 : Forces 13 101 15 [1,5,0,9,11,2,10,14,8,0,3,4] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step406760 : Forces 13 101 15 [1,5,0,9,11,2,10,0,8,14,3,4] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step354761 : Forces 13 101 14 [1,5,0,9,11,2,10,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step406757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406758⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406759⟩, True.intro⟩, step406760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264798 : Forces 13 101 13 [1,5,0,9,11,2,10,0,8,0,3,4] [] Required := by
  refine advance 4 6 ?_ step354761
  decide +kernel

theorem step176899 : Forces 13 101 12 [1,5,0,9,11,2,10,0,8,0,3,4] [] Required := by
  refine advance 5 7 ?_ step264798
  decide +kernel

theorem step354762 : Forces 13 101 14 [1,5,0,9,0,2,10,11,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step354763 : Forces 13 101 14 [1,5,13,9,0,2,10,11,8,0,3,4] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step406761 : Forces 13 101 15 [1,5,0,9,13,2,10,11,8,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step406762 : Forces 13 101 15 [1,5,14,9,13,2,10,11,8,0,3,4] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step406763 : Forces 13 101 15 [1,5,0,9,13,2,10,11,8,14,3,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step354764 : Forces 13 101 14 [1,5,0,9,13,2,10,11,8,0,3,4] [] Required := by
  refine splitGap ?_ step406761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354765 : Forces 13 101 14 [1,5,0,9,0,2,10,11,8,13,3,4] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step264799 : Forces 13 101 13 [1,5,0,9,0,2,10,11,8,0,3,4] [] Required := by
  refine splitGap ?_ step354762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354763⟩, True.intro⟩, step354764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176900 : Forces 13 101 12 [1,5,0,9,0,2,10,11,8,0,3,4] [] Required := by
  refine advance 5 7 ?_ step264799
  decide +kernel

theorem step176901 : Forces 13 101 12 [1,5,0,9,0,2,10,0,8,11,3,4] [] Required := by
  refine priced 16 [(1,p 0x2a4a0e25061e394824418820c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x26420e21061e314824318818c2)] ?_
  decide +kernel

theorem step109992 : Forces 13 101 11 [1,5,0,9,0,2,10,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step176897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176898⟩, True.intro⟩, step176899⟩, True.intro⟩, True.intro⟩, step176900⟩, True.intro⟩, step176901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176902 : Forces 13 101 12 [1,5,0,9,0,2,0,10,8,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step264800 : Forces 13 101 13 [1,5,11,9,0,2,0,10,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step264801 : Forces 13 101 13 [1,5,11,9,12,2,0,10,8,0,3,4] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730939439c8)] ?_
  decide +kernel

theorem step354766 : Forces 13 101 14 [1,5,11,9,0,2,12,10,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step354767 : Forces 13 101 14 [1,5,11,9,13,2,12,10,8,0,3,4] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step354768 : Forces 13 101 14 [1,5,11,9,0,2,12,10,8,13,3,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step264802 : Forces 13 101 13 [1,5,11,9,0,2,12,10,8,0,3,4] [] Required := by
  refine splitGap ?_ step354766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354767⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264803 : Forces 13 101 13 [1,5,11,9,0,2,0,10,8,12,3,4] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step176903 : Forces 13 101 12 [1,5,11,9,0,2,0,10,8,0,3,4] [] Required := by
  refine splitGap ?_ step264800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264801⟩, True.intro⟩, step264802⟩, True.intro⟩, True.intro⟩, step264803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264804 : Forces 13 101 13 [1,5,0,9,11,2,0,10,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step264805 : Forces 13 101 13 [1,5,12,9,11,2,0,10,8,0,3,4] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step264806 : Forces 13 101 13 [1,5,0,9,11,2,12,10,8,0,3,4] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step264807 : Forces 13 101 13 [1,5,0,9,11,2,0,10,8,12,3,4] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step176904 : Forces 13 101 12 [1,5,0,9,11,2,0,10,8,0,3,4] [] Required := by
  refine splitGap ?_ step264804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264805⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264806⟩, True.intro⟩, True.intro⟩, step264807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264808 : Forces 13 101 13 [1,5,0,9,0,2,11,10,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step264809 : Forces 13 101 13 [1,5,12,9,0,2,11,10,8,0,3,4] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step264810 : Forces 13 101 13 [1,5,0,9,12,2,11,10,8,0,3,4] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step264811 : Forces 13 101 13 [1,5,0,9,0,2,11,10,8,12,3,4] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step176905 : Forces 13 101 12 [1,5,0,9,0,2,11,10,8,0,3,4] [] Required := by
  refine splitGap ?_ step264808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264809⟩, True.intro⟩, step264810⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176906 : Forces 13 101 12 [1,5,0,9,0,2,0,10,8,11,3,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step109993 : Forces 13 101 11 [1,5,0,9,0,2,0,10,8,0,3,4] [] Required := by
  refine splitGap ?_ step176902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176903⟩, True.intro⟩, step176904⟩, True.intro⟩, step176905⟩, True.intro⟩, True.intro⟩, step176906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109994 : Forces 13 101 11 [1,5,0,9,0,2,0,0,8,10,3,4] [] Required := by
  refine priced 10 [(1,p 0x5d120e61e314824418820c2),(1,p 0x4d120e61e314824318818c2)] ?_
  decide +kernel

theorem step57713 : Forces 13 101 10 [1,5,0,9,0,2,0,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step109989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109990⟩, True.intro⟩, step109991⟩, True.intro⟩, step109992⟩, step109993⟩, True.intro⟩, step109994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109995 : Forces 13 101 11 [1,5,0,0,9,2,0,0,8,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step264812 : Forces 13 101 13 [1,5,10,0,9,2,0,0,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step264813 : Forces 13 101 13 [1,5,10,12,9,2,0,0,8,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step264814 : Forces 13 101 13 [1,5,10,0,9,2,12,0,8,0,3,4] [] Required := by
  refine priced 9998 [(588,p 0xc98a499250712830941478c41862083102),(2353,p 0x16a5084202108)] ?_
  decide +kernel

theorem step354769 : Forces 13 101 14 [1,5,10,0,9,2,0,12,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step354770 : Forces 13 101 14 [1,5,10,13,9,2,0,12,8,0,3,4] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step354771 : Forces 13 101 14 [1,5,10,0,9,2,13,12,8,0,3,4] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step354772 : Forces 13 101 14 [1,5,10,0,9,2,0,12,8,13,3,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step264815 : Forces 13 101 13 [1,5,10,0,9,2,0,12,8,0,3,4] [] Required := by
  refine splitGap ?_ step354769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354770⟩, True.intro⟩, True.intro⟩, step354771⟩, True.intro⟩, True.intro⟩, step354772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264816 : Forces 13 101 13 [1,5,10,0,9,2,0,0,8,12,3,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step176907 : Forces 13 101 12 [1,5,10,0,9,2,0,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step264812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264813⟩, True.intro⟩, True.intro⟩, step264814⟩, step264815⟩, True.intro⟩, step264816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109996 : Forces 13 101 11 [1,5,10,0,9,2,0,0,8,0,3,4] [] Required := by
  refine advance 4 6 ?_ step176907
  decide +kernel

theorem step264817 : Forces 13 101 13 [1,5,0,10,9,2,0,0,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step264818 : Forces 13 101 13 [1,5,12,10,9,2,0,0,8,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step354773 : Forces 13 101 14 [1,5,0,10,9,2,12,0,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step354774 : Forces 13 101 14 [1,5,13,10,9,2,12,0,8,0,3,4] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step354775 : Forces 13 101 14 [1,5,0,10,9,2,12,13,8,0,3,4] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step354776 : Forces 13 101 14 [1,5,0,10,9,2,12,0,8,13,3,4] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step264819 : Forces 13 101 13 [1,5,0,10,9,2,12,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step354773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354774⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354775⟩, True.intro⟩, step354776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354777 : Forces 13 101 14 [1,5,0,10,9,2,0,12,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step354778 : Forces 13 101 14 [1,5,13,10,9,2,0,12,8,0,3,4] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step406764 : Forces 13 101 15 [1,5,0,10,9,2,13,12,8,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step406765 : Forces 13 101 15 [1,5,14,10,9,2,13,12,8,0,3,4] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step406766 : Forces 13 101 15 [1,5,0,10,9,2,13,12,8,14,3,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step354779 : Forces 13 101 14 [1,5,0,10,9,2,13,12,8,0,3,4] [] Required := by
  refine splitGap ?_ step406764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406765⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354780 : Forces 13 101 14 [1,5,0,10,9,2,0,12,8,13,3,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step264820 : Forces 13 101 13 [1,5,0,10,9,2,0,12,8,0,3,4] [] Required := by
  refine splitGap ?_ step354777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354778⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354779⟩, True.intro⟩, True.intro⟩, step354780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264821 : Forces 13 101 13 [1,5,0,10,9,2,0,0,8,12,3,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step176908 : Forces 13 101 12 [1,5,0,10,9,2,0,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step264817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264818⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264819⟩, step264820⟩, True.intro⟩, step264821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109997 : Forces 13 101 11 [1,5,0,10,9,2,0,0,8,0,3,4] [] Required := by
  refine advance 4 6 ?_ step176908
  decide +kernel

theorem step354781 : Forces 13 101 14 [1,5,0,0,9,2,10,0,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step406767 : Forces 13 101 15 [1,5,13,0,9,2,10,0,8,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step433333 : Forces 13 101 16 [1,5,13,14,9,2,10,0,8,0,3,4] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step433334 : Forces 13 101 16 [1,5,13,14,9,2,10,15,8,0,3,4] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step433335 : Forces 13 101 16 [1,5,13,14,9,2,10,0,8,15,3,4] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step406768 : Forces 13 101 15 [1,5,13,14,9,2,10,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step433333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433334⟩, True.intro⟩, step433335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step433336 : Forces 13 101 16 [1,5,13,0,9,2,10,14,8,0,3,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step433337 : Forces 13 101 16 [1,5,13,15,9,2,10,14,8,0,3,4] [] Required := by
  refine collision 3 5 6 8 24 ?_
  decide +kernel

theorem step433338 : Forces 13 101 16 [1,5,13,0,9,2,10,14,8,15,3,4] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step406769 : Forces 13 101 15 [1,5,13,0,9,2,10,14,8,0,3,4] [] Required := by
  refine splitGap ?_ step433336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406770 : Forces 13 101 15 [1,5,13,0,9,2,10,0,8,14,3,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step354782 : Forces 13 101 14 [1,5,13,0,9,2,10,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step406767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406768⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406769⟩, True.intro⟩, step406770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406771 : Forces 13 101 15 [1,5,0,13,9,2,10,0,8,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step433339 : Forces 13 101 16 [1,5,14,13,9,2,10,0,8,0,3,4] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step433340 : Forces 13 101 16 [1,5,14,13,9,2,10,15,8,0,3,4] [] Required := by
  refine collision 0 4 6 9 33 ?_
  decide +kernel

theorem step433341 : Forces 13 101 16 [1,5,14,13,9,2,10,0,8,15,3,4] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step406772 : Forces 13 101 15 [1,5,14,13,9,2,10,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step433339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433340⟩, True.intro⟩, step433341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406773 : Forces 13 101 15 [1,5,0,13,9,2,10,14,8,0,3,4] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step406774 : Forces 13 101 15 [1,5,0,13,9,2,10,0,8,14,3,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step354783 : Forces 13 101 14 [1,5,0,13,9,2,10,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step406771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406773⟩, True.intro⟩, step406774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354784 : Forces 13 101 14 [1,5,0,0,9,2,10,13,8,0,3,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step354785 : Forces 13 101 14 [1,5,0,0,9,2,10,0,8,13,3,4] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step264822 : Forces 13 101 13 [1,5,0,0,9,2,10,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step354781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354782⟩, step354783⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354784⟩, True.intro⟩, step354785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176909 : Forces 13 101 12 [1,5,0,0,9,2,10,0,8,0,3,4] [] Required := by
  refine advance 5 7 ?_ step264822
  decide +kernel

theorem step109998 : Forces 13 101 11 [1,5,0,0,9,2,10,0,8,0,3,4] [] Required := by
  refine advance 4 6 ?_ step176909
  decide +kernel

theorem step264823 : Forces 13 101 13 [1,5,0,0,9,2,0,10,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step264824 : Forces 13 101 13 [1,5,12,0,9,2,0,10,8,0,3,4] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step354786 : Forces 13 101 14 [1,5,0,12,9,2,0,10,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step354787 : Forces 13 101 14 [1,5,13,12,9,2,0,10,8,0,3,4] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step354788 : Forces 13 101 14 [1,5,0,12,9,2,13,10,8,0,3,4] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step354789 : Forces 13 101 14 [1,5,0,12,9,2,0,10,8,13,3,4] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step264825 : Forces 13 101 13 [1,5,0,12,9,2,0,10,8,0,3,4] [] Required := by
  refine splitGap ?_ step354786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354787⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354788⟩, True.intro⟩, True.intro⟩, step354789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354790 : Forces 13 101 14 [1,5,0,0,9,2,12,10,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step354791 : Forces 13 101 14 [1,5,13,0,9,2,12,10,8,0,3,4] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step354792 : Forces 13 101 14 [1,5,0,13,9,2,12,10,8,0,3,4] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step354793 : Forces 13 101 14 [1,5,0,0,9,2,12,10,8,13,3,4] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step264826 : Forces 13 101 13 [1,5,0,0,9,2,12,10,8,0,3,4] [] Required := by
  refine splitGap ?_ step354790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354791⟩, step354792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354794 : Forces 13 101 14 [1,5,0,0,9,2,0,10,8,12,3,4] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step354795 : Forces 13 101 14 [1,5,13,0,9,2,0,10,8,12,3,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step406775 : Forces 13 101 15 [1,5,0,13,9,2,0,10,8,12,3,4] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step406776 : Forces 13 101 15 [1,5,14,13,9,2,0,10,8,12,3,4] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step406777 : Forces 13 101 15 [1,5,0,13,9,2,14,10,8,12,3,4] [] Required := by
  refine collision 3 6 6 8 24 ?_
  decide +kernel

theorem step354796 : Forces 13 101 14 [1,5,0,13,9,2,0,10,8,12,3,4] [] Required := by
  refine splitGap ?_ step406775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406776⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354797 : Forces 13 101 14 [1,5,0,0,9,2,13,10,8,12,3,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step264827 : Forces 13 101 13 [1,5,0,0,9,2,0,10,8,12,3,4] [] Required := by
  refine splitGap ?_ step354794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354795⟩, step354796⟩, True.intro⟩, True.intro⟩, step354797⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176910 : Forces 13 101 12 [1,5,0,0,9,2,0,10,8,0,3,4] [] Required := by
  refine splitGap ?_ step264823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264824⟩, step264825⟩, True.intro⟩, True.intro⟩, step264826⟩, True.intro⟩, True.intro⟩, step264827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109999 : Forces 13 101 11 [1,5,0,0,9,2,0,10,8,0,3,4] [] Required := by
  refine advance 4 6 ?_ step176910
  decide +kernel

theorem step110000 : Forces 13 101 11 [1,5,0,0,9,2,0,0,8,10,3,4] [] Required := by
  refine priced 10000 [(1667,p 0x4d11ce60e728d1c318818c2),(1666,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step57714 : Forces 13 101 10 [1,5,0,0,9,2,0,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step109995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109996⟩, step109997⟩, True.intro⟩, True.intro⟩, step109998⟩, step109999⟩, True.intro⟩, step110000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110001 : Forces 13 101 11 [1,5,0,0,0,2,9,0,8,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step264828 : Forces 13 101 13 [1,5,10,0,0,2,9,0,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step354798 : Forces 13 101 14 [1,5,10,12,0,2,9,0,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step354799 : Forces 13 101 14 [1,5,10,12,13,2,9,0,8,0,3,4] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step354800 : Forces 13 101 14 [1,5,10,12,0,2,9,13,8,0,3,4] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step354801 : Forces 13 101 14 [1,5,10,12,0,2,9,0,8,13,3,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step264829 : Forces 13 101 13 [1,5,10,12,0,2,9,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step354798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354799⟩, True.intro⟩, True.intro⟩, step354800⟩, True.intro⟩, step354801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264830 : Forces 13 101 13 [1,5,10,0,12,2,9,0,8,0,3,4] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step354802 : Forces 13 101 14 [1,5,10,0,0,2,9,12,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step354803 : Forces 13 101 14 [1,5,10,13,0,2,9,12,8,0,3,4] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step354804 : Forces 13 101 14 [1,5,10,0,13,2,9,12,8,0,3,4] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step354805 : Forces 13 101 14 [1,5,10,0,0,2,9,12,8,13,3,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step264831 : Forces 13 101 13 [1,5,10,0,0,2,9,12,8,0,3,4] [] Required := by
  refine splitGap ?_ step354802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354803⟩, step354804⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264832 : Forces 13 101 13 [1,5,10,0,0,2,9,0,8,12,3,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step176911 : Forces 13 101 12 [1,5,10,0,0,2,9,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step264828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264829⟩, step264830⟩, True.intro⟩, True.intro⟩, step264831⟩, True.intro⟩, step264832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110002 : Forces 13 101 11 [1,5,10,0,0,2,9,0,8,0,3,4] [] Required := by
  refine advance 5 7 ?_ step176911
  decide +kernel

theorem step264833 : Forces 13 101 13 [1,5,0,10,0,2,9,0,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step354806 : Forces 13 101 14 [1,5,12,10,0,2,9,0,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step354807 : Forces 13 101 14 [1,5,12,10,13,2,9,0,8,0,3,4] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step354808 : Forces 13 101 14 [1,5,12,10,0,2,9,13,8,0,3,4] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step354809 : Forces 13 101 14 [1,5,12,10,0,2,9,0,8,13,3,4] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step264834 : Forces 13 101 13 [1,5,12,10,0,2,9,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step354806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354807⟩, True.intro⟩, True.intro⟩, step354808⟩, True.intro⟩, step354809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354810 : Forces 13 101 14 [1,5,0,10,12,2,9,0,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step354811 : Forces 13 101 14 [1,5,13,10,12,2,9,0,8,0,3,4] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step354812 : Forces 13 101 14 [1,5,0,10,12,2,9,13,8,0,3,4] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step354813 : Forces 13 101 14 [1,5,0,10,12,2,9,0,8,13,3,4] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step264835 : Forces 13 101 13 [1,5,0,10,12,2,9,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step354810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354812⟩, True.intro⟩, step354813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354814 : Forces 13 101 14 [1,5,0,10,0,2,9,12,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step354815 : Forces 13 101 14 [1,5,13,10,0,2,9,12,8,0,3,4] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step354816 : Forces 13 101 14 [1,5,0,10,13,2,9,12,8,0,3,4] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step354817 : Forces 13 101 14 [1,5,0,10,0,2,9,12,8,13,3,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step264836 : Forces 13 101 13 [1,5,0,10,0,2,9,12,8,0,3,4] [] Required := by
  refine splitGap ?_ step354814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354815⟩, True.intro⟩, step354816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264837 : Forces 13 101 13 [1,5,0,10,0,2,9,0,8,12,3,4] [] Required := by
  refine priced 10 [(1,p 0x264a0e25061e314824418820c2),(1,p 0x26420e21061e314824318818c2)] ?_
  decide +kernel

theorem step176912 : Forces 13 101 12 [1,5,0,10,0,2,9,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step264833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264834⟩, True.intro⟩, step264835⟩, True.intro⟩, True.intro⟩, step264836⟩, True.intro⟩, step264837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110003 : Forces 13 101 11 [1,5,0,10,0,2,9,0,8,0,3,4] [] Required := by
  refine advance 5 7 ?_ step176912
  decide +kernel

theorem step354818 : Forces 13 101 14 [1,5,0,0,10,2,9,0,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step406778 : Forces 13 101 15 [1,5,13,0,10,2,9,0,8,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step433342 : Forces 13 101 16 [1,5,13,14,10,2,9,0,8,0,3,4] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step433343 : Forces 13 101 16 [1,5,13,14,10,2,9,15,8,0,3,4] [] Required := by
  refine collision 1 4 6 9 32 ?_
  decide +kernel

theorem step433344 : Forces 13 101 16 [1,5,13,14,10,2,9,0,8,15,3,4] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step406779 : Forces 13 101 15 [1,5,13,14,10,2,9,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step433342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433343⟩, True.intro⟩, step433344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step433345 : Forces 13 101 16 [1,5,13,0,10,2,9,14,8,0,3,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step433346 : Forces 13 101 16 [1,5,13,15,10,2,9,14,8,0,3,4] [] Required := by
  refine collision 1 4 5 9 33 ?_
  decide +kernel

theorem step433347 : Forces 13 101 16 [1,5,13,0,10,2,9,14,8,15,3,4] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step406780 : Forces 13 101 15 [1,5,13,0,10,2,9,14,8,0,3,4] [] Required := by
  refine splitGap ?_ step433345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433346⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406781 : Forces 13 101 15 [1,5,13,0,10,2,9,0,8,14,3,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step354819 : Forces 13 101 14 [1,5,13,0,10,2,9,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step406778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406779⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406780⟩, True.intro⟩, step406781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406782 : Forces 13 101 15 [1,5,0,13,10,2,9,0,8,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step433348 : Forces 13 101 16 [1,5,14,13,10,2,9,0,8,0,3,4] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step433349 : Forces 13 101 16 [1,5,14,13,10,2,9,15,8,0,3,4] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step433350 : Forces 13 101 16 [1,5,14,13,10,2,9,0,8,15,3,4] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step406783 : Forces 13 101 15 [1,5,14,13,10,2,9,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step433348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433349⟩, True.intro⟩, step433350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406784 : Forces 13 101 15 [1,5,0,13,10,2,9,14,8,0,3,4] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step406785 : Forces 13 101 15 [1,5,0,13,10,2,9,0,8,14,3,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step354820 : Forces 13 101 14 [1,5,0,13,10,2,9,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step406782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406784⟩, True.intro⟩, step406785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354821 : Forces 13 101 14 [1,5,0,0,10,2,9,13,8,0,3,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step354822 : Forces 13 101 14 [1,5,0,0,10,2,9,0,8,13,3,4] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step264838 : Forces 13 101 13 [1,5,0,0,10,2,9,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step354818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354819⟩, step354820⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354821⟩, True.intro⟩, step354822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176913 : Forces 13 101 12 [1,5,0,0,10,2,9,0,8,0,3,4] [] Required := by
  refine advance 4 6 ?_ step264838
  decide +kernel

theorem step110004 : Forces 13 101 11 [1,5,0,0,10,2,9,0,8,0,3,4] [] Required := by
  refine advance 5 7 ?_ step176913
  decide +kernel

theorem step264839 : Forces 13 101 13 [1,5,0,0,0,2,9,10,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step264840 : Forces 13 101 13 [1,5,12,0,0,2,9,10,8,0,3,4] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step354823 : Forces 13 101 14 [1,5,0,12,0,2,9,10,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step354824 : Forces 13 101 14 [1,5,13,12,0,2,9,10,8,0,3,4] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step354825 : Forces 13 101 14 [1,5,0,12,13,2,9,10,8,0,3,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step354826 : Forces 13 101 14 [1,5,0,12,0,2,9,10,8,13,3,4] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step264841 : Forces 13 101 13 [1,5,0,12,0,2,9,10,8,0,3,4] [] Required := by
  refine splitGap ?_ step354823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354824⟩, True.intro⟩, step354825⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354827 : Forces 13 101 14 [1,5,0,0,12,2,9,10,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step354828 : Forces 13 101 14 [1,5,13,0,12,2,9,10,8,0,3,4] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step354829 : Forces 13 101 14 [1,5,0,13,12,2,9,10,8,0,3,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step354830 : Forces 13 101 14 [1,5,0,0,12,2,9,10,8,13,3,4] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step264842 : Forces 13 101 13 [1,5,0,0,12,2,9,10,8,0,3,4] [] Required := by
  refine splitGap ?_ step354827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354828⟩, step354829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264843 : Forces 13 101 13 [1,5,0,0,0,2,9,10,8,12,3,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step176914 : Forces 13 101 12 [1,5,0,0,0,2,9,10,8,0,3,4] [] Required := by
  refine splitGap ?_ step264839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264840⟩, step264841⟩, step264842⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110005 : Forces 13 101 11 [1,5,0,0,0,2,9,10,8,0,3,4] [] Required := by
  refine advance 5 7 ?_ step176914
  decide +kernel

theorem step110006 : Forces 13 101 11 [1,5,0,0,0,2,9,0,8,10,3,4] [] Required := by
  refine priced 10002 [(476,p 0x5c941c4a0c3cd24418820c2),(953,p 0x4c941c420c3cd24418820c2),(1428,p 0x842069218c6)] ?_
  decide +kernel

theorem step57715 : Forces 13 101 10 [1,5,0,0,0,2,9,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step110001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110002⟩, step110003⟩, step110004⟩, True.intro⟩, True.intro⟩, step110005⟩, True.intro⟩, step110006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110007 : Forces 13 101 11 [1,5,0,0,0,2,0,9,8,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step176915 : Forces 13 101 12 [1,5,10,0,0,2,0,9,8,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step264844 : Forces 13 101 13 [1,5,10,11,0,2,0,9,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step264845 : Forces 13 101 13 [1,5,10,11,12,2,0,9,8,0,3,4] [] Required := by
  refine priced 9999 [(667,p 0xc98a48c520992730839439c8),(666,p 0x3262924c839839ca)] ?_
  decide +kernel

theorem step264846 : Forces 13 101 13 [1,5,10,11,0,2,12,9,8,0,3,4] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step264847 : Forces 13 101 13 [1,5,10,11,0,2,0,9,8,12,3,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step176916 : Forces 13 101 12 [1,5,10,11,0,2,0,9,8,0,3,4] [] Required := by
  refine splitGap ?_ step264844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264845⟩, True.intro⟩, step264846⟩, True.intro⟩, True.intro⟩, step264847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264848 : Forces 13 101 13 [1,5,10,0,11,2,0,9,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step264849 : Forces 13 101 13 [1,5,10,12,11,2,0,9,8,0,3,4] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730939439c8)] ?_
  decide +kernel

theorem step264850 : Forces 13 101 13 [1,5,10,0,11,2,12,9,8,0,3,4] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step264851 : Forces 13 101 13 [1,5,10,0,11,2,0,9,8,12,3,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step176917 : Forces 13 101 12 [1,5,10,0,11,2,0,9,8,0,3,4] [] Required := by
  refine splitGap ?_ step264848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264849⟩, True.intro⟩, True.intro⟩, step264850⟩, True.intro⟩, True.intro⟩, step264851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264852 : Forces 13 101 13 [1,5,10,0,0,2,11,9,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step264853 : Forces 13 101 13 [1,5,10,12,0,2,11,9,8,0,3,4] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step264854 : Forces 13 101 13 [1,5,10,0,12,2,11,9,8,0,3,4] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step264855 : Forces 13 101 13 [1,5,10,0,0,2,11,9,8,12,3,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step176918 : Forces 13 101 12 [1,5,10,0,0,2,11,9,8,0,3,4] [] Required := by
  refine splitGap ?_ step264852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264853⟩, step264854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176919 : Forces 13 101 12 [1,5,10,0,0,2,0,9,8,11,3,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e68841842082102)] ?_
  decide +kernel

theorem step110008 : Forces 13 101 11 [1,5,10,0,0,2,0,9,8,0,3,4] [] Required := by
  refine splitGap ?_ step176915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176916⟩, step176917⟩, True.intro⟩, step176918⟩, True.intro⟩, True.intro⟩, step176919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176920 : Forces 13 101 12 [1,5,0,10,0,2,0,9,8,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step176921 : Forces 13 101 12 [1,5,11,10,0,2,0,9,8,0,3,4] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step264856 : Forces 13 101 13 [1,5,0,10,11,2,0,9,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step264857 : Forces 13 101 13 [1,5,12,10,11,2,0,9,8,0,3,4] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step264858 : Forces 13 101 13 [1,5,0,10,11,2,12,9,8,0,3,4] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step264859 : Forces 13 101 13 [1,5,0,10,11,2,0,9,8,12,3,4] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step176922 : Forces 13 101 12 [1,5,0,10,11,2,0,9,8,0,3,4] [] Required := by
  refine splitGap ?_ step264856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264857⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264858⟩, True.intro⟩, True.intro⟩, step264859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264860 : Forces 13 101 13 [1,5,0,10,0,2,11,9,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step264861 : Forces 13 101 13 [1,5,12,10,0,2,11,9,8,0,3,4] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step264862 : Forces 13 101 13 [1,5,0,10,12,2,11,9,8,0,3,4] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step264863 : Forces 13 101 13 [1,5,0,10,0,2,11,9,8,12,3,4] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step176923 : Forces 13 101 12 [1,5,0,10,0,2,11,9,8,0,3,4] [] Required := by
  refine splitGap ?_ step264860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264861⟩, True.intro⟩, step264862⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176924 : Forces 13 101 12 [1,5,0,10,0,2,0,9,8,11,3,4] [] Required := by
  refine priced 10 [(1,p 0x1120e61e314824418820c2),(1,p 0x1120e61e314824318818c2)] ?_
  decide +kernel

theorem step110009 : Forces 13 101 11 [1,5,0,10,0,2,0,9,8,0,3,4] [] Required := by
  refine splitGap ?_ step176920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176921⟩, True.intro⟩, step176922⟩, True.intro⟩, step176923⟩, True.intro⟩, True.intro⟩, step176924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176925 : Forces 13 101 12 [1,5,0,0,10,2,0,9,8,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step176926 : Forces 13 101 12 [1,5,11,0,10,2,0,9,8,0,3,4] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step354831 : Forces 13 101 14 [1,5,0,11,10,2,0,9,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step354832 : Forces 13 101 14 [1,5,13,11,10,2,0,9,8,0,3,4] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step354833 : Forces 13 101 14 [1,5,0,11,10,2,13,9,8,0,3,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step354834 : Forces 13 101 14 [1,5,0,11,10,2,0,9,8,13,3,4] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step264864 : Forces 13 101 13 [1,5,0,11,10,2,0,9,8,0,3,4] [] Required := by
  refine splitGap ?_ step354831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354832⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354833⟩, True.intro⟩, True.intro⟩, step354834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176927 : Forces 13 101 12 [1,5,0,11,10,2,0,9,8,0,3,4] [] Required := by
  refine advance 4 6 ?_ step264864
  decide +kernel

theorem step406786 : Forces 13 101 15 [1,5,0,0,10,2,11,9,8,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step406787 : Forces 13 101 15 [1,5,14,0,10,2,11,9,8,0,3,4] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step433351 : Forces 13 101 16 [1,5,0,14,10,2,11,9,8,0,3,4] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step433352 : Forces 13 101 16 [1,5,15,14,10,2,11,9,8,0,3,4] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step433353 : Forces 13 101 16 [1,5,0,14,10,2,11,9,8,15,3,4] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step406788 : Forces 13 101 15 [1,5,0,14,10,2,11,9,8,0,3,4] [] Required := by
  refine splitGap ?_ step433351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433352⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406789 : Forces 13 101 15 [1,5,0,0,10,2,11,9,8,14,3,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step354835 : Forces 13 101 14 [1,5,0,0,10,2,11,9,8,0,3,4] [] Required := by
  refine splitGap ?_ step406786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406787⟩, step406788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264865 : Forces 13 101 13 [1,5,0,0,10,2,11,9,8,0,3,4] [] Required := by
  refine advance 5 7 ?_ step354835
  decide +kernel

theorem step176928 : Forces 13 101 12 [1,5,0,0,10,2,11,9,8,0,3,4] [] Required := by
  refine advance 4 6 ?_ step264865
  decide +kernel

theorem step176929 : Forces 13 101 12 [1,5,0,0,10,2,0,9,8,11,3,4] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step110010 : Forces 13 101 11 [1,5,0,0,10,2,0,9,8,0,3,4] [] Required := by
  refine splitGap ?_ step176925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176926⟩, step176927⟩, True.intro⟩, True.intro⟩, step176928⟩, True.intro⟩, True.intro⟩, step176929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176930 : Forces 13 101 12 [1,5,0,0,0,2,10,9,8,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step176931 : Forces 13 101 12 [1,5,11,0,0,2,10,9,8,0,3,4] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step354836 : Forces 13 101 14 [1,5,0,11,0,2,10,9,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step354837 : Forces 13 101 14 [1,5,13,11,0,2,10,9,8,0,3,4] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step406790 : Forces 13 101 15 [1,5,0,11,13,2,10,9,8,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step406791 : Forces 13 101 15 [1,5,14,11,13,2,10,9,8,0,3,4] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step406792 : Forces 13 101 15 [1,5,0,11,13,2,10,9,8,14,3,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step354838 : Forces 13 101 14 [1,5,0,11,13,2,10,9,8,0,3,4] [] Required := by
  refine splitGap ?_ step406790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354839 : Forces 13 101 14 [1,5,0,11,0,2,10,9,8,13,3,4] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step264866 : Forces 13 101 13 [1,5,0,11,0,2,10,9,8,0,3,4] [] Required := by
  refine splitGap ?_ step354836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354837⟩, True.intro⟩, step354838⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176932 : Forces 13 101 12 [1,5,0,11,0,2,10,9,8,0,3,4] [] Required := by
  refine advance 5 7 ?_ step264866
  decide +kernel

theorem step406793 : Forces 13 101 15 [1,5,0,0,11,2,10,9,8,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step406794 : Forces 13 101 15 [1,5,14,0,11,2,10,9,8,0,3,4] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step406795 : Forces 13 101 15 [1,5,0,14,11,2,10,9,8,0,3,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step406796 : Forces 13 101 15 [1,5,0,0,11,2,10,9,8,14,3,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step354840 : Forces 13 101 14 [1,5,0,0,11,2,10,9,8,0,3,4] [] Required := by
  refine splitGap ?_ step406793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406794⟩, step406795⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264867 : Forces 13 101 13 [1,5,0,0,11,2,10,9,8,0,3,4] [] Required := by
  refine advance 4 6 ?_ step354840
  decide +kernel

theorem step176933 : Forces 13 101 12 [1,5,0,0,11,2,10,9,8,0,3,4] [] Required := by
  refine advance 5 7 ?_ step264867
  decide +kernel

theorem step176934 : Forces 13 101 12 [1,5,0,0,0,2,10,9,8,11,3,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step110011 : Forces 13 101 11 [1,5,0,0,0,2,10,9,8,0,3,4] [] Required := by
  refine splitGap ?_ step176930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176931⟩, step176932⟩, step176933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110012 : Forces 13 101 11 [1,5,0,0,0,2,0,9,8,10,3,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step57716 : Forces 13 101 10 [1,5,0,0,0,2,0,9,8,0,3,4] [] Required := by
  refine splitGap ?_ step110007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110008⟩, step110009⟩, step110010⟩, True.intro⟩, step110011⟩, True.intro⟩, True.intro⟩, step110012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57717 : Forces 13 101 10 [1,5,0,0,0,2,0,0,8,9,3,4] [] Required := by
  refine priced 99 [(5,p 0xca641cc3cd24418820c2),(7,p 0x9a641cc3cd24418820c2),(3,p 0x9a241cc3cd1c318818c2),(6,p 0x99e39cc34d1c318818c2)] ?_
  decide +kernel

end Pure13L101
