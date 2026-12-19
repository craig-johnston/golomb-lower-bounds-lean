import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step59817 : Forces 13 101 10 [1,5,0,0,8,0,0,2,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step112337 : Forces 13 101 11 [1,5,9,0,8,0,0,2,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step112338 : Forces 13 101 11 [1,5,9,10,8,0,0,2,0,0,3,4] [] Required := by
  refine priced 7 [(1,p 0x32b9694134483143188)] ?_
  decide +kernel

theorem step179872 : Forces 13 101 12 [1,5,9,0,8,10,0,2,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step179873 : Forces 13 101 12 [1,5,9,11,8,10,0,2,0,0,3,4] [] Required := by
  refine priced 9999 [(833,p 0x1964c4a0992730839441c8),(834,p 0x194c94a041ce)] ?_
  decide +kernel

theorem step267763 : Forces 13 101 13 [1,5,9,0,8,10,11,2,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step267764 : Forces 13 101 13 [1,5,9,12,8,10,11,2,0,0,3,4] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step267765 : Forces 13 101 13 [1,5,9,0,8,10,11,2,12,0,3,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step267766 : Forces 13 101 13 [1,5,9,0,8,10,11,2,0,12,3,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step179874 : Forces 13 101 12 [1,5,9,0,8,10,11,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step267763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267765⟩, step267766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179875 : Forces 13 101 12 [1,5,9,0,8,10,0,2,11,0,3,4] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730839468a41852082902),(1,p 0x14a50839c2108)] ?_
  decide +kernel

theorem step179876 : Forces 13 101 12 [1,5,9,0,8,10,0,2,0,11,3,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step112339 : Forces 13 101 11 [1,5,9,0,8,10,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step179872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179873⟩, True.intro⟩, True.intro⟩, step179874⟩, True.intro⟩, step179875⟩, step179876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179877 : Forces 13 101 12 [1,5,9,0,8,0,10,2,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step179878 : Forces 13 101 12 [1,5,9,11,8,0,10,2,0,0,3,4] [] Required := by
  refine priced 5 [(1,p 0xca64a50252722318a),(1,p 0x174c94a0318c)] ?_
  decide +kernel

theorem step357336 : Forces 13 101 14 [1,5,9,0,8,11,10,2,0,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step357337 : Forces 13 101 14 [1,5,9,13,8,11,10,2,0,0,3,4] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step357338 : Forces 13 101 14 [1,5,9,0,8,11,10,2,13,0,3,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step357339 : Forces 13 101 14 [1,5,9,0,8,11,10,2,0,13,3,4] [] Required := by
  refine priced 8 [(1,p 0x264a502c420c2104),(1,p 0x4c94a02908),(2,p 0x4c94a02108)] ?_
  decide +kernel

theorem step267767 : Forces 13 101 13 [1,5,9,0,8,11,10,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step357336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step357337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357338⟩, step357339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179879 : Forces 13 101 12 [1,5,9,0,8,11,10,2,0,0,3,4] [] Required := by
  refine advance 6 8 ?_ step267767
  decide +kernel

theorem step179880 : Forces 13 101 12 [1,5,9,0,8,0,10,2,11,0,3,4] [] Required := by
  refine priced 10000 [(3333,p 0x18a5063182108),(6667,p 0x63182108)] ?_
  decide +kernel

theorem step179881 : Forces 13 101 12 [1,5,9,0,8,0,10,2,0,11,3,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step112340 : Forces 13 101 11 [1,5,9,0,8,0,10,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step179877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179878⟩, True.intro⟩, step179879⟩, True.intro⟩, True.intro⟩, step179880⟩, step179881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112341 : Forces 13 101 11 [1,5,9,0,8,0,0,2,10,0,3,4] [] Required := by
  refine priced 9997 [(1034,p 0x19314918a4134c831468a41852082902),(345,p 0x5a944463182108),(345,p 0x4463182108),(345,p 0x1e318c)] ?_
  decide +kernel

theorem step112342 : Forces 13 101 11 [1,5,9,0,8,0,0,2,0,10,3,4] [] Required := by
  refine priced 9 [(1,p 0x2a4a5044f18c5162106),(1,p 0x264a5044d18c5162106),(1,p 0x99294113463142908),(1,p 0x99294113463142108)] ?_
  decide +kernel

theorem step59818 : Forces 13 101 10 [1,5,9,0,8,0,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step112337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112338⟩, True.intro⟩, step112339⟩, step112340⟩, True.intro⟩, step112341⟩, step112342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112343 : Forces 13 101 11 [1,5,0,9,8,0,0,2,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step112344 : Forces 13 101 11 [1,5,10,9,8,0,0,2,0,0,3,4] [] Required := by
  refine priced 7 [(1,p 0x32b9694134483143188)] ?_
  decide +kernel

theorem step179882 : Forces 13 101 12 [1,5,0,9,8,10,0,2,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step179883 : Forces 13 101 12 [1,5,11,9,8,10,0,2,0,0,3,4] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step267768 : Forces 13 101 13 [1,5,0,9,8,10,11,2,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step267769 : Forces 13 101 13 [1,5,12,9,8,10,11,2,0,0,3,4] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step267770 : Forces 13 101 13 [1,5,0,9,8,10,11,2,12,0,3,4] [] Required := by
  refine priced 9 [(1,p 0x64c52462902c518828c2)] ?_
  decide +kernel

theorem step408069 : Forces 13 101 15 [1,5,0,9,8,10,11,2,0,12,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step408070 : Forces 13 101 15 [1,5,14,9,8,10,11,2,0,12,3,4] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step408071 : Forces 13 101 15 [1,5,0,9,8,10,11,2,14,12,3,4] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step357340 : Forces 13 101 14 [1,5,0,9,8,10,11,2,0,12,3,4] [] Required := by
  refine splitGap ?_ step408069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408071⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267771 : Forces 13 101 13 [1,5,0,9,8,10,11,2,0,12,3,4] [] Required := by
  refine advance 6 8 ?_ step357340
  decide +kernel

theorem step179884 : Forces 13 101 12 [1,5,0,9,8,10,11,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step267768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267770⟩, step267771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179885 : Forces 13 101 12 [1,5,0,9,8,10,0,2,11,0,3,4] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730839441c834518828c2),(527,p 0x64c52462904c939841ca2c518828c2)] ?_
  decide +kernel

theorem step179886 : Forces 13 101 12 [1,5,0,9,8,10,0,2,0,11,3,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step112345 : Forces 13 101 11 [1,5,0,9,8,10,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step179882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179883⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179884⟩, True.intro⟩, step179885⟩, step179886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179887 : Forces 13 101 12 [1,5,0,9,8,0,10,2,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step179888 : Forces 13 101 12 [1,5,11,9,8,0,10,2,0,0,3,4] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step357341 : Forces 13 101 14 [1,5,0,9,8,11,10,2,0,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step357342 : Forces 13 101 14 [1,5,13,9,8,11,10,2,0,0,3,4] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step357343 : Forces 13 101 14 [1,5,0,9,8,11,10,2,13,0,3,4] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step408072 : Forces 13 101 15 [1,5,0,9,8,11,10,2,0,13,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step408073 : Forces 13 101 15 [1,5,14,9,8,11,10,2,0,13,3,4] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step408074 : Forces 13 101 15 [1,5,0,9,8,11,10,2,14,13,3,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step357344 : Forces 13 101 14 [1,5,0,9,8,11,10,2,0,13,3,4] [] Required := by
  refine splitGap ?_ step408072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408073⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408074⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267772 : Forces 13 101 13 [1,5,0,9,8,11,10,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step357341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357342⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357343⟩, step357344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179889 : Forces 13 101 12 [1,5,0,9,8,11,10,2,0,0,3,4] [] Required := by
  refine advance 6 8 ?_ step267772
  decide +kernel

theorem step179890 : Forces 13 101 12 [1,5,0,9,8,0,10,2,11,0,3,4] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step357345 : Forces 13 101 14 [1,5,0,9,8,0,10,2,0,11,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step357346 : Forces 13 101 14 [1,5,13,9,8,0,10,2,0,11,3,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step433835 : Forces 13 101 16 [1,5,0,9,8,13,10,2,0,11,3,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433836 : Forces 13 101 16 [1,5,15,9,8,13,10,2,0,11,3,4] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step433837 : Forces 13 101 16 [1,5,0,9,8,13,10,2,15,11,3,4] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step408075 : Forces 13 101 15 [1,5,0,9,8,13,10,2,0,11,3,4] [] Required := by
  refine splitGap ?_ step433835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433836⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433837⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357347 : Forces 13 101 14 [1,5,0,9,8,13,10,2,0,11,3,4] [] Required := by
  refine advance 9 11 ?_ step408075
  decide +kernel

theorem step357348 : Forces 13 101 14 [1,5,0,9,8,0,10,2,13,11,3,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step267773 : Forces 13 101 13 [1,5,0,9,8,0,10,2,0,11,3,4] [] Required := by
  refine splitGap ?_ step357345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357346⟩, True.intro⟩, True.intro⟩, step357347⟩, True.intro⟩, True.intro⟩, step357348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179891 : Forces 13 101 12 [1,5,0,9,8,0,10,2,0,11,3,4] [] Required := by
  refine advance 6 8 ?_ step267773
  decide +kernel

theorem step112346 : Forces 13 101 11 [1,5,0,9,8,0,10,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step179887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179888⟩, True.intro⟩, True.intro⟩, step179889⟩, True.intro⟩, True.intro⟩, step179890⟩, step179891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112347 : Forces 13 101 11 [1,5,0,9,8,0,0,2,10,0,3,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step112348 : Forces 13 101 11 [1,5,0,9,8,0,0,2,0,10,3,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step59819 : Forces 13 101 10 [1,5,0,9,8,0,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step112343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112344⟩, True.intro⟩, True.intro⟩, step112345⟩, step112346⟩, True.intro⟩, step112347⟩, step112348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112349 : Forces 13 101 11 [1,5,0,0,8,9,0,2,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step179892 : Forces 13 101 12 [1,5,10,0,8,9,0,2,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step267774 : Forces 13 101 13 [1,5,10,11,8,9,0,2,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step267775 : Forces 13 101 13 [1,5,10,11,8,9,12,2,0,0,3,4] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step267776 : Forces 13 101 13 [1,5,10,11,8,9,0,2,12,0,3,4] [] Required := by
  refine priced 9999 [(270,p 0xc98a48c520a92730939439c8),(541,p 0x64c52462904c939849ca),(270,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step267777 : Forces 13 101 13 [1,5,10,11,8,9,0,2,0,12,3,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step179893 : Forces 13 101 12 [1,5,10,11,8,9,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step267774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267775⟩, True.intro⟩, step267776⟩, step267777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267778 : Forces 13 101 13 [1,5,10,0,8,9,11,2,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step267779 : Forces 13 101 13 [1,5,10,12,8,9,11,2,0,0,3,4] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step267780 : Forces 13 101 13 [1,5,10,0,8,9,11,2,12,0,3,4] [] Required := by
  refine priced 2 [(1,p 0xb5282108),(1,p 0x2108)] ?_
  decide +kernel

theorem step267781 : Forces 13 101 13 [1,5,10,0,8,9,11,2,0,12,3,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step179894 : Forces 13 101 12 [1,5,10,0,8,9,11,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step267778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267780⟩, step267781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267782 : Forces 13 101 13 [1,5,10,0,8,9,0,2,11,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step267783 : Forces 13 101 13 [1,5,10,12,8,9,0,2,11,0,3,4] [] Required := by
  refine priced 9999 [(270,p 0xc98a48c520a92730939439c8),(541,p 0x64c52462904c939849ca),(270,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step267784 : Forces 13 101 13 [1,5,10,0,8,9,12,2,11,0,3,4] [] Required := by
  refine priced 2 [(1,p 0xb5282108),(1,p 0x2108)] ?_
  decide +kernel

theorem step267785 : Forces 13 101 13 [1,5,10,0,8,9,0,2,11,12,3,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step179895 : Forces 13 101 12 [1,5,10,0,8,9,0,2,11,0,3,4] [] Required := by
  refine splitGap ?_ step267782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267783⟩, True.intro⟩, True.intro⟩, step267784⟩, True.intro⟩, True.intro⟩, step267785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179896 : Forces 13 101 12 [1,5,10,0,8,9,0,2,0,11,3,4] [] Required := by
  refine priced 4 [(1,p 0x264a5020e7162106),(1,p 0x992940839c2108)] ?_
  decide +kernel

theorem step112350 : Forces 13 101 11 [1,5,10,0,8,9,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step179892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179893⟩, True.intro⟩, True.intro⟩, step179894⟩, True.intro⟩, step179895⟩, step179896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179897 : Forces 13 101 12 [1,5,0,10,8,9,0,2,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step179898 : Forces 13 101 12 [1,5,11,10,8,9,0,2,0,0,3,4] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step267786 : Forces 13 101 13 [1,5,0,10,8,9,11,2,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step267787 : Forces 13 101 13 [1,5,12,10,8,9,11,2,0,0,3,4] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step267788 : Forces 13 101 13 [1,5,0,10,8,9,11,2,12,0,3,4] [] Required := by
  refine priced 9 [(1,p 0x64c52462902c518828c2)] ?_
  decide +kernel

theorem step408076 : Forces 13 101 15 [1,5,0,10,8,9,11,2,0,12,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step408077 : Forces 13 101 15 [1,5,14,10,8,9,11,2,0,12,3,4] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step408078 : Forces 13 101 15 [1,5,0,10,8,9,11,2,14,12,3,4] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step357349 : Forces 13 101 14 [1,5,0,10,8,9,11,2,0,12,3,4] [] Required := by
  refine splitGap ?_ step408076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408078⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267789 : Forces 13 101 13 [1,5,0,10,8,9,11,2,0,12,3,4] [] Required := by
  refine advance 6 8 ?_ step357349
  decide +kernel

theorem step179899 : Forces 13 101 12 [1,5,0,10,8,9,11,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step267786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267787⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267788⟩, step267789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179900 : Forces 13 101 12 [1,5,0,10,8,9,0,2,11,0,3,4] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730839441c834518828c2),(527,p 0x64c52462904c939841ca2c518828c2)] ?_
  decide +kernel

theorem step179901 : Forces 13 101 12 [1,5,0,10,8,9,0,2,0,11,3,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step112351 : Forces 13 101 11 [1,5,0,10,8,9,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step179897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179898⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179899⟩, True.intro⟩, step179900⟩, step179901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179902 : Forces 13 101 12 [1,5,0,0,8,9,10,2,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step179903 : Forces 13 101 12 [1,5,11,0,8,9,10,2,0,0,3,4] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step179904 : Forces 13 101 12 [1,5,0,11,8,9,10,2,0,0,3,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step179905 : Forces 13 101 12 [1,5,0,0,8,9,10,2,11,0,3,4] [] Required := by
  refine priced 9997 [(833,p 0x326292314818a39134518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step179906 : Forces 13 101 12 [1,5,0,0,8,9,10,2,0,11,3,4] [] Required := by
  refine priced 10006 [(455,p 0x64c4a0624e252612929134518828c2),(1818,p 0x992940b1c318818c2),(909,p 0x2108)] ?_
  decide +kernel

theorem step112352 : Forces 13 101 11 [1,5,0,0,8,9,10,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step179902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179903⟩, step179904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179905⟩, step179906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179907 : Forces 13 101 12 [1,5,0,0,8,9,0,2,10,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step179908 : Forces 13 101 12 [1,5,11,0,8,9,0,2,10,0,3,4] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step179909 : Forces 13 101 12 [1,5,0,11,8,9,0,2,10,0,3,4] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730839441c834518828c2),(527,p 0x64c52462904c939841ca2c518828c2)] ?_
  decide +kernel

theorem step179910 : Forces 13 101 12 [1,5,0,0,8,9,11,2,10,0,3,4] [] Required := by
  refine priced 9997 [(833,p 0x326292314818a39134518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step179911 : Forces 13 101 12 [1,5,0,0,8,9,0,2,10,11,3,4] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step112353 : Forces 13 101 11 [1,5,0,0,8,9,0,2,10,0,3,4] [] Required := by
  refine splitGap ?_ step179907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179908⟩, step179909⟩, True.intro⟩, True.intro⟩, step179910⟩, True.intro⟩, True.intro⟩, step179911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112354 : Forces 13 101 11 [1,5,0,0,8,9,0,2,0,10,3,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step59820 : Forces 13 101 10 [1,5,0,0,8,9,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step112349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112350⟩, step112351⟩, True.intro⟩, True.intro⟩, step112352⟩, True.intro⟩, step112353⟩, step112354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112355 : Forces 13 101 11 [1,5,0,0,8,0,9,2,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step267790 : Forces 13 101 13 [1,5,10,0,8,0,9,2,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step357350 : Forces 13 101 14 [1,5,10,12,8,0,9,2,0,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step357351 : Forces 13 101 14 [1,5,10,12,8,13,9,2,0,0,3,4] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step357352 : Forces 13 101 14 [1,5,10,12,8,0,9,2,13,0,3,4] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step357353 : Forces 13 101 14 [1,5,10,12,8,0,9,2,0,13,3,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step267791 : Forces 13 101 13 [1,5,10,12,8,0,9,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step357350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357351⟩, True.intro⟩, True.intro⟩, step357352⟩, step357353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357354 : Forces 13 101 14 [1,5,10,0,8,12,9,2,0,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step357355 : Forces 13 101 14 [1,5,10,13,8,12,9,2,0,0,3,4] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step357356 : Forces 13 101 14 [1,5,10,0,8,12,9,2,13,0,3,4] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step357357 : Forces 13 101 14 [1,5,10,0,8,12,9,2,0,13,3,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step267792 : Forces 13 101 13 [1,5,10,0,8,12,9,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step357354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step357355⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357356⟩, step357357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267793 : Forces 13 101 13 [1,5,10,0,8,0,9,2,12,0,3,4] [] Required := by
  refine priced 2 [(1,p 0x16a5063182108),(1,p 0x63182108)] ?_
  decide +kernel

theorem step267794 : Forces 13 101 13 [1,5,10,0,8,0,9,2,0,12,3,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step179912 : Forces 13 101 12 [1,5,10,0,8,0,9,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step267790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267791⟩, True.intro⟩, step267792⟩, True.intro⟩, True.intro⟩, step267793⟩, step267794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112356 : Forces 13 101 11 [1,5,10,0,8,0,9,2,0,0,3,4] [] Required := by
  refine advance 6 8 ?_ step179912
  decide +kernel

theorem step267795 : Forces 13 101 13 [1,5,0,10,8,0,9,2,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step267796 : Forces 13 101 13 [1,5,12,10,8,0,9,2,0,0,3,4] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step357358 : Forces 13 101 14 [1,5,0,10,8,12,9,2,0,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step357359 : Forces 13 101 14 [1,5,13,10,8,12,9,2,0,0,3,4] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step357360 : Forces 13 101 14 [1,5,0,10,8,12,9,2,13,0,3,4] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step357361 : Forces 13 101 14 [1,5,0,10,8,12,9,2,0,13,3,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step267797 : Forces 13 101 13 [1,5,0,10,8,12,9,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step357358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357360⟩, step357361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267798 : Forces 13 101 13 [1,5,0,10,8,0,9,2,12,0,3,4] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e4c831441882c518828c2),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step357362 : Forces 13 101 14 [1,5,0,10,8,0,9,2,0,12,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step357363 : Forces 13 101 14 [1,5,13,10,8,0,9,2,0,12,3,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step408079 : Forces 13 101 15 [1,5,0,10,8,13,9,2,0,12,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step408080 : Forces 13 101 15 [1,5,14,10,8,13,9,2,0,12,3,4] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step408081 : Forces 13 101 15 [1,5,0,10,8,13,9,2,14,12,3,4] [] Required := by
  refine collision 3 6 7 11 31 ?_
  decide +kernel

theorem step357364 : Forces 13 101 14 [1,5,0,10,8,13,9,2,0,12,3,4] [] Required := by
  refine splitGap ?_ step408079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408080⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408081⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357365 : Forces 13 101 14 [1,5,0,10,8,0,9,2,13,12,3,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step267799 : Forces 13 101 13 [1,5,0,10,8,0,9,2,0,12,3,4] [] Required := by
  refine splitGap ?_ step357362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357363⟩, True.intro⟩, True.intro⟩, step357364⟩, True.intro⟩, True.intro⟩, step357365⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179913 : Forces 13 101 12 [1,5,0,10,8,0,9,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step267795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267796⟩, True.intro⟩, True.intro⟩, step267797⟩, True.intro⟩, True.intro⟩, step267798⟩, step267799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112357 : Forces 13 101 11 [1,5,0,10,8,0,9,2,0,0,3,4] [] Required := by
  refine advance 6 8 ?_ step179913
  decide +kernel

theorem step267800 : Forces 13 101 13 [1,5,0,0,8,10,9,2,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step267801 : Forces 13 101 13 [1,5,12,0,8,10,9,2,0,0,3,4] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step357366 : Forces 13 101 14 [1,5,0,12,8,10,9,2,0,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step357367 : Forces 13 101 14 [1,5,13,12,8,10,9,2,0,0,3,4] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step357368 : Forces 13 101 14 [1,5,0,12,8,10,9,2,13,0,3,4] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step357369 : Forces 13 101 14 [1,5,0,12,8,10,9,2,0,13,3,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step267802 : Forces 13 101 13 [1,5,0,12,8,10,9,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step357366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357367⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357368⟩, step357369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267803 : Forces 13 101 13 [1,5,0,0,8,10,9,2,12,0,3,4] [] Required := by
  refine priced 10005 [(556,p 0x326292314818a39134518828c2),(1111,p 0x18a50b1c318818c2),(1111,p 0x1218c6)] ?_
  decide +kernel

theorem step267804 : Forces 13 101 13 [1,5,0,0,8,10,9,2,0,12,3,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step179914 : Forces 13 101 12 [1,5,0,0,8,10,9,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step267800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267801⟩, step267802⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267803⟩, step267804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112358 : Forces 13 101 11 [1,5,0,0,8,10,9,2,0,0,3,4] [] Required := by
  refine advance 6 8 ?_ step179914
  decide +kernel

theorem step112359 : Forces 13 101 11 [1,5,0,0,8,0,9,2,10,0,3,4] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992629134518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step267805 : Forces 13 101 13 [1,5,0,0,8,0,9,2,0,10,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step267806 : Forces 13 101 13 [1,5,12,0,8,0,9,2,0,10,3,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step408082 : Forces 13 101 15 [1,5,0,12,8,0,9,2,0,10,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step408083 : Forces 13 101 15 [1,5,14,12,8,0,9,2,0,10,3,4] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step408084 : Forces 13 101 15 [1,5,0,12,8,14,9,2,0,10,3,4] [] Required := by
  refine priced 13 [(1,p 0xc98940c49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step408085 : Forces 13 101 15 [1,5,0,12,8,0,9,2,14,10,3,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step357370 : Forces 13 101 14 [1,5,0,12,8,0,9,2,0,10,3,4] [] Required := by
  refine splitGap ?_ step408082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408083⟩, True.intro⟩, True.intro⟩, step408084⟩, True.intro⟩, True.intro⟩, step408085⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267807 : Forces 13 101 13 [1,5,0,12,8,0,9,2,0,10,3,4] [] Required := by
  refine advance 9 11 ?_ step357370
  decide +kernel

theorem step408086 : Forces 13 101 15 [1,5,0,0,8,12,9,2,0,10,3,4] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step408087 : Forces 13 101 15 [1,5,14,0,8,12,9,2,0,10,3,4] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step433838 : Forces 13 101 16 [1,5,0,14,8,12,9,2,0,10,3,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433839 : Forces 13 101 16 [1,5,15,14,8,12,9,2,0,10,3,4] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step433840 : Forces 13 101 16 [1,5,0,14,8,12,9,2,15,10,3,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step408088 : Forces 13 101 15 [1,5,0,14,8,12,9,2,0,10,3,4] [] Required := by
  refine splitGap ?_ step433838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433839⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408089 : Forces 13 101 15 [1,5,0,0,8,12,9,2,14,10,3,4] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step357371 : Forces 13 101 14 [1,5,0,0,8,12,9,2,0,10,3,4] [] Required := by
  refine splitGap ?_ step408086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408087⟩, step408088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267808 : Forces 13 101 13 [1,5,0,0,8,12,9,2,0,10,3,4] [] Required := by
  refine advance 9 11 ?_ step357371
  decide +kernel

theorem step267809 : Forces 13 101 13 [1,5,0,0,8,0,9,2,12,10,3,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step179915 : Forces 13 101 12 [1,5,0,0,8,0,9,2,0,10,3,4] [] Required := by
  refine splitGap ?_ step267805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267806⟩, step267807⟩, True.intro⟩, step267808⟩, True.intro⟩, True.intro⟩, step267809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112360 : Forces 13 101 11 [1,5,0,0,8,0,9,2,0,10,3,4] [] Required := by
  refine advance 6 8 ?_ step179915
  decide +kernel

theorem step59821 : Forces 13 101 10 [1,5,0,0,8,0,9,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step112355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112356⟩, step112357⟩, True.intro⟩, step112358⟩, True.intro⟩, True.intro⟩, step112359⟩, step112360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59822 : Forces 13 101 10 [1,5,0,0,8,0,0,2,9,0,3,4] [] Required := by
  refine priced 10000 [(333,p 0x32629231482e992628f34518828c2),(334,p 0x32629231482a992628d34518828c2),(333,p 0x326292314826990628d2c518828c2),(333,p 0x631818c6)] ?_
  decide +kernel

theorem step112361 : Forces 13 101 11 [1,5,0,0,8,0,0,2,0,9,3,4] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step112362 : Forces 13 101 11 [1,5,10,0,8,0,0,2,0,9,3,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step179916 : Forces 13 101 12 [1,5,0,10,8,0,0,2,0,9,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step179917 : Forces 13 101 12 [1,5,11,10,8,0,0,2,0,9,3,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step357372 : Forces 13 101 14 [1,5,0,10,8,11,0,2,0,9,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step357373 : Forces 13 101 14 [1,5,13,10,8,11,0,2,0,9,3,4] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step408090 : Forces 13 101 15 [1,5,0,10,8,11,13,2,0,9,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step408091 : Forces 13 101 15 [1,5,14,10,8,11,13,2,0,9,3,4] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step408092 : Forces 13 101 15 [1,5,0,10,8,11,13,2,14,9,3,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step357374 : Forces 13 101 14 [1,5,0,10,8,11,13,2,0,9,3,4] [] Required := by
  refine splitGap ?_ step408090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357375 : Forces 13 101 14 [1,5,0,10,8,11,0,2,13,9,3,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step267810 : Forces 13 101 13 [1,5,0,10,8,11,0,2,0,9,3,4] [] Required := by
  refine splitGap ?_ step357372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357373⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357374⟩, True.intro⟩, step357375⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179918 : Forces 13 101 12 [1,5,0,10,8,11,0,2,0,9,3,4] [] Required := by
  refine advance 9 11 ?_ step267810
  decide +kernel

theorem step408093 : Forces 13 101 15 [1,5,0,10,8,0,11,2,0,9,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step408094 : Forces 13 101 15 [1,5,14,10,8,0,11,2,0,9,3,4] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e4483143188)] ?_
  decide +kernel

theorem step433841 : Forces 13 101 16 [1,5,0,10,8,14,11,2,0,9,3,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433842 : Forces 13 101 16 [1,5,15,10,8,14,11,2,0,9,3,4] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step433843 : Forces 13 101 16 [1,5,0,10,8,14,11,2,15,9,3,4] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step408095 : Forces 13 101 15 [1,5,0,10,8,14,11,2,0,9,3,4] [] Required := by
  refine splitGap ?_ step433841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433842⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433843⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408096 : Forces 13 101 15 [1,5,0,10,8,0,11,2,14,9,3,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step357376 : Forces 13 101 14 [1,5,0,10,8,0,11,2,0,9,3,4] [] Required := by
  refine splitGap ?_ step408093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408094⟩, True.intro⟩, True.intro⟩, step408095⟩, True.intro⟩, True.intro⟩, step408096⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267811 : Forces 13 101 13 [1,5,0,10,8,0,11,2,0,9,3,4] [] Required := by
  refine advance 6 8 ?_ step357376
  decide +kernel

theorem step179919 : Forces 13 101 12 [1,5,0,10,8,0,11,2,0,9,3,4] [] Required := by
  refine advance 9 11 ?_ step267811
  decide +kernel

theorem step179920 : Forces 13 101 12 [1,5,0,10,8,0,0,2,11,9,3,4] [] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step112363 : Forces 13 101 11 [1,5,0,10,8,0,0,2,0,9,3,4] [] Required := by
  refine splitGap ?_ step179916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179917⟩, True.intro⟩, True.intro⟩, step179918⟩, step179919⟩, True.intro⟩, step179920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179921 : Forces 13 101 12 [1,5,0,0,8,10,0,2,0,9,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step179922 : Forces 13 101 12 [1,5,11,0,8,10,0,2,0,9,3,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step357377 : Forces 13 101 14 [1,5,0,11,8,10,0,2,0,9,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step357378 : Forces 13 101 14 [1,5,13,11,8,10,0,2,0,9,3,4] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step408097 : Forces 13 101 15 [1,5,0,11,8,10,13,2,0,9,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step408098 : Forces 13 101 15 [1,5,14,11,8,10,13,2,0,9,3,4] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step408099 : Forces 13 101 15 [1,5,0,11,8,10,13,2,14,9,3,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step357379 : Forces 13 101 14 [1,5,0,11,8,10,13,2,0,9,3,4] [] Required := by
  refine splitGap ?_ step408097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408099⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357380 : Forces 13 101 14 [1,5,0,11,8,10,0,2,13,9,3,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step267812 : Forces 13 101 13 [1,5,0,11,8,10,0,2,0,9,3,4] [] Required := by
  refine splitGap ?_ step357377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357378⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357379⟩, True.intro⟩, step357380⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179923 : Forces 13 101 12 [1,5,0,11,8,10,0,2,0,9,3,4] [] Required := by
  refine advance 9 11 ?_ step267812
  decide +kernel

theorem step408100 : Forces 13 101 15 [1,5,0,0,8,10,11,2,0,9,3,4] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step408101 : Forces 13 101 15 [1,5,14,0,8,10,11,2,0,9,3,4] [] Required := by
  refine priced 2 [(1,p 0x4c94a02108),(1,p 0x2108)] ?_
  decide +kernel

theorem step433844 : Forces 13 101 16 [1,5,0,14,8,10,11,2,0,9,3,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433845 : Forces 13 101 16 [1,5,15,14,8,10,11,2,0,9,3,4] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step433846 : Forces 13 101 16 [1,5,0,14,8,10,11,2,15,9,3,4] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step408102 : Forces 13 101 15 [1,5,0,14,8,10,11,2,0,9,3,4] [] Required := by
  refine splitGap ?_ step433844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433846⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408103 : Forces 13 101 15 [1,5,0,0,8,10,11,2,14,9,3,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step357381 : Forces 13 101 14 [1,5,0,0,8,10,11,2,0,9,3,4] [] Required := by
  refine splitGap ?_ step408100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408101⟩, step408102⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408103⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267813 : Forces 13 101 13 [1,5,0,0,8,10,11,2,0,9,3,4] [] Required := by
  refine advance 6 8 ?_ step357381
  decide +kernel

theorem step179924 : Forces 13 101 12 [1,5,0,0,8,10,11,2,0,9,3,4] [] Required := by
  refine advance 9 11 ?_ step267813
  decide +kernel

theorem step179925 : Forces 13 101 12 [1,5,0,0,8,10,0,2,11,9,3,4] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step112364 : Forces 13 101 11 [1,5,0,0,8,10,0,2,0,9,3,4] [] Required := by
  refine splitGap ?_ step179921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179922⟩, step179923⟩, True.intro⟩, True.intro⟩, step179924⟩, True.intro⟩, step179925⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112365 : Forces 13 101 11 [1,5,0,0,8,0,10,2,0,9,3,4] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step112366 : Forces 13 101 11 [1,5,0,0,8,0,0,2,10,9,3,4] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step59823 : Forces 13 101 10 [1,5,0,0,8,0,0,2,0,9,3,4] [] Required := by
  refine splitGap ?_ step112361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112362⟩, step112363⟩, True.intro⟩, step112364⟩, step112365⟩, True.intro⟩, step112366⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27855 : Forces 13 101 9 [1,5,0,0,8,0,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step59817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59818⟩, step59819⟩, True.intro⟩, step59820⟩, step59821⟩, True.intro⟩, step59822⟩, step59823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59824 : Forces 13 101 10 [1,5,0,0,0,8,0,2,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
