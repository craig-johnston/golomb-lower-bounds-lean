import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step90293 : Forces 13 101 10 [1,7,0,0,0,6,0,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step153443 : Forces 13 101 11 [1,7,9,0,0,6,0,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step234831 : Forces 13 101 12 [1,7,9,10,0,6,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step234832 : Forces 13 101 12 [1,7,9,10,11,6,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step234833 : Forces 13 101 12 [1,7,9,10,0,6,11,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step330323 : Forces 13 101 13 [1,7,9,10,0,6,0,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step395137 : Forces 13 101 14 [1,7,9,10,12,6,0,11,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step395138 : Forces 13 101 14 [1,7,9,10,12,6,13,11,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step395139 : Forces 13 101 14 [1,7,9,10,12,6,0,11,4,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step330324 : Forces 13 101 13 [1,7,9,10,12,6,0,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step395137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395138⟩, True.intro⟩, True.intro⟩, step395139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330325 : Forces 13 101 13 [1,7,9,10,0,6,12,11,4,0,3,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step330326 : Forces 13 101 13 [1,7,9,10,0,6,0,11,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step234834 : Forces 13 101 12 [1,7,9,10,0,6,0,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step330323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330324⟩, True.intro⟩, step330325⟩, True.intro⟩, True.intro⟩, step330326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234835 : Forces 13 101 12 [1,7,9,10,0,6,0,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step153444 : Forces 13 101 11 [1,7,9,10,0,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234832⟩, True.intro⟩, step234833⟩, step234834⟩, True.intro⟩, step234835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153445 : Forces 13 101 11 [1,7,9,0,10,6,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step153446 : Forces 13 101 11 [1,7,9,0,0,6,10,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step234836 : Forces 13 101 12 [1,7,9,0,0,6,0,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step330327 : Forces 13 101 13 [1,7,9,11,0,6,0,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step395140 : Forces 13 101 14 [1,7,9,11,12,6,0,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step395141 : Forces 13 101 14 [1,7,9,11,12,6,13,10,4,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step395142 : Forces 13 101 14 [1,7,9,11,12,6,0,10,4,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step330328 : Forces 13 101 13 [1,7,9,11,12,6,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step395140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395141⟩, True.intro⟩, True.intro⟩, step395142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330329 : Forces 13 101 13 [1,7,9,11,0,6,12,10,4,0,3,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step330330 : Forces 13 101 13 [1,7,9,11,0,6,0,10,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step234837 : Forces 13 101 12 [1,7,9,11,0,6,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330328⟩, True.intro⟩, step330329⟩, True.intro⟩, True.intro⟩, step330330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234838 : Forces 13 101 12 [1,7,9,0,11,6,0,10,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step234839 : Forces 13 101 12 [1,7,9,0,0,6,11,10,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step234840 : Forces 13 101 12 [1,7,9,0,0,6,0,10,4,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step153447 : Forces 13 101 11 [1,7,9,0,0,6,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step234836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234837⟩, step234838⟩, True.intro⟩, step234839⟩, True.intro⟩, True.intro⟩, step234840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153448 : Forces 13 101 11 [1,7,9,0,0,6,0,0,4,10,3,2] [] Required := by
  refine collision 0 3 8 11 17 ?_
  decide +kernel

theorem step90294 : Forces 13 101 10 [1,7,9,0,0,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153444⟩, step153445⟩, True.intro⟩, step153446⟩, step153447⟩, True.intro⟩, step153448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153449 : Forces 13 101 11 [1,7,0,9,0,6,0,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step234841 : Forces 13 101 12 [1,7,10,9,0,6,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step234842 : Forces 13 101 12 [1,7,10,9,11,6,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step234843 : Forces 13 101 12 [1,7,10,9,0,6,11,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step330331 : Forces 13 101 13 [1,7,10,9,0,6,0,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step330332 : Forces 13 101 13 [1,7,10,9,12,6,0,11,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step330333 : Forces 13 101 13 [1,7,10,9,0,6,12,11,4,0,3,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step330334 : Forces 13 101 13 [1,7,10,9,0,6,0,11,4,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step234844 : Forces 13 101 12 [1,7,10,9,0,6,0,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step330331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330332⟩, True.intro⟩, step330333⟩, True.intro⟩, True.intro⟩, step330334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234845 : Forces 13 101 12 [1,7,10,9,0,6,0,0,4,11,3,2] [] Required := by
  refine collision 0 3 8 11 18 ?_
  decide +kernel

theorem step153450 : Forces 13 101 11 [1,7,10,9,0,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234842⟩, True.intro⟩, step234843⟩, step234844⟩, True.intro⟩, step234845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234846 : Forces 13 101 12 [1,7,0,9,10,6,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step234847 : Forces 13 101 12 [1,7,11,9,10,6,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step330335 : Forces 13 101 13 [1,7,0,9,10,6,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330336 : Forces 13 101 13 [1,7,12,9,10,6,11,0,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step330337 : Forces 13 101 13 [1,7,0,9,10,6,11,12,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step330338 : Forces 13 101 13 [1,7,0,9,10,6,11,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step234848 : Forces 13 101 12 [1,7,0,9,10,6,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330337⟩, True.intro⟩, step330338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330339 : Forces 13 101 13 [1,7,0,9,10,6,0,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step330340 : Forces 13 101 13 [1,7,12,9,10,6,0,11,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step395143 : Forces 13 101 14 [1,7,0,9,10,6,12,11,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step395144 : Forces 13 101 14 [1,7,13,9,10,6,12,11,4,0,3,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step395145 : Forces 13 101 14 [1,7,0,9,10,6,12,11,4,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step330341 : Forces 13 101 13 [1,7,0,9,10,6,12,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step395143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330342 : Forces 13 101 13 [1,7,0,9,10,6,0,11,4,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step234849 : Forces 13 101 12 [1,7,0,9,10,6,0,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step330339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330340⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330341⟩, True.intro⟩, True.intro⟩, step330342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234850 : Forces 13 101 12 [1,7,0,9,10,6,0,0,4,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step153451 : Forces 13 101 11 [1,7,0,9,10,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234847⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234848⟩, step234849⟩, True.intro⟩, step234850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234851 : Forces 13 101 12 [1,7,0,9,0,6,10,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step330343 : Forces 13 101 13 [1,7,11,9,0,6,10,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step330344 : Forces 13 101 13 [1,7,11,9,12,6,10,0,4,0,3,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step330345 : Forces 13 101 13 [1,7,11,9,0,6,10,12,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step330346 : Forces 13 101 13 [1,7,11,9,0,6,10,0,4,12,3,2] [] Required := by
  refine collision 0 3 8 11 19 ?_
  decide +kernel

theorem step234852 : Forces 13 101 12 [1,7,11,9,0,6,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330344⟩, True.intro⟩, True.intro⟩, step330345⟩, True.intro⟩, step330346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330347 : Forces 13 101 13 [1,7,0,9,11,6,10,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330348 : Forces 13 101 13 [1,7,12,9,11,6,10,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step330349 : Forces 13 101 13 [1,7,0,9,11,6,10,12,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step330350 : Forces 13 101 13 [1,7,0,9,11,6,10,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step234853 : Forces 13 101 12 [1,7,0,9,11,6,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330348⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330349⟩, True.intro⟩, step330350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330351 : Forces 13 101 13 [1,7,0,9,0,6,10,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step330352 : Forces 13 101 13 [1,7,12,9,0,6,10,11,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step330353 : Forces 13 101 13 [1,7,0,9,12,6,10,11,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step330354 : Forces 13 101 13 [1,7,0,9,0,6,10,11,4,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step234854 : Forces 13 101 12 [1,7,0,9,0,6,10,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step330351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330352⟩, True.intro⟩, step330353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234855 : Forces 13 101 12 [1,7,0,9,0,6,10,0,4,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step153452 : Forces 13 101 11 [1,7,0,9,0,6,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234852⟩, True.intro⟩, step234853⟩, True.intro⟩, True.intro⟩, step234854⟩, True.intro⟩, step234855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234856 : Forces 13 101 12 [1,7,0,9,0,6,0,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step330355 : Forces 13 101 13 [1,7,11,9,0,6,0,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step330356 : Forces 13 101 13 [1,7,11,9,12,6,0,10,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step330357 : Forces 13 101 13 [1,7,11,9,0,6,12,10,4,0,3,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step330358 : Forces 13 101 13 [1,7,11,9,0,6,0,10,4,12,3,2] [] Required := by
  refine collision 0 3 8 11 19 ?_
  decide +kernel

theorem step234857 : Forces 13 101 12 [1,7,11,9,0,6,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330356⟩, True.intro⟩, step330357⟩, True.intro⟩, True.intro⟩, step330358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330359 : Forces 13 101 13 [1,7,0,9,11,6,0,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step330360 : Forces 13 101 13 [1,7,12,9,11,6,0,10,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step330361 : Forces 13 101 13 [1,7,0,9,11,6,12,10,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step330362 : Forces 13 101 13 [1,7,0,9,11,6,0,10,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step234858 : Forces 13 101 12 [1,7,0,9,11,6,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330360⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330361⟩, True.intro⟩, True.intro⟩, step330362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330363 : Forces 13 101 13 [1,7,0,9,0,6,11,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step330364 : Forces 13 101 13 [1,7,12,9,0,6,11,10,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step330365 : Forces 13 101 13 [1,7,0,9,12,6,11,10,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step330366 : Forces 13 101 13 [1,7,0,9,0,6,11,10,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step234859 : Forces 13 101 12 [1,7,0,9,0,6,11,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330364⟩, True.intro⟩, step330365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234860 : Forces 13 101 12 [1,7,0,9,0,6,0,10,4,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step153453 : Forces 13 101 11 [1,7,0,9,0,6,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step234856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234857⟩, True.intro⟩, step234858⟩, True.intro⟩, step234859⟩, True.intro⟩, True.intro⟩, step234860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153454 : Forces 13 101 11 [1,7,0,9,0,6,0,0,4,10,3,2] [] Required := by
  refine priced 33 [(2,p 0x65320e61e314824418820c2),(5,p 0x4d11ce61a314824318818c2),(1,p 0x99e39cc34529018c6)] ?_
  decide +kernel

theorem step90295 : Forces 13 101 10 [1,7,0,9,0,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153450⟩, True.intro⟩, step153451⟩, True.intro⟩, step153452⟩, step153453⟩, True.intro⟩, step153454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153455 : Forces 13 101 11 [1,7,0,0,9,6,0,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step234861 : Forces 13 101 12 [1,7,10,0,9,6,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step330367 : Forces 13 101 13 [1,7,10,11,9,6,0,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step330368 : Forces 13 101 13 [1,7,10,11,9,6,12,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step395146 : Forces 13 101 14 [1,7,10,11,9,6,0,12,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step395147 : Forces 13 101 14 [1,7,10,11,9,6,13,12,4,0,3,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step395148 : Forces 13 101 14 [1,7,10,11,9,6,0,12,4,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step330369 : Forces 13 101 13 [1,7,10,11,9,6,0,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step395146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395147⟩, True.intro⟩, True.intro⟩, step395148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330370 : Forces 13 101 13 [1,7,10,11,9,6,0,0,4,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step234862 : Forces 13 101 12 [1,7,10,11,9,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330368⟩, step330369⟩, True.intro⟩, step330370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234863 : Forces 13 101 12 [1,7,10,0,9,6,11,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step234864 : Forces 13 101 12 [1,7,10,0,9,6,0,11,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step234865 : Forces 13 101 12 [1,7,10,0,9,6,0,0,4,11,3,2] [] Required := by
  refine collision 0 3 8 11 18 ?_
  decide +kernel

theorem step153456 : Forces 13 101 11 [1,7,10,0,9,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234862⟩, True.intro⟩, True.intro⟩, step234863⟩, step234864⟩, True.intro⟩, step234865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234866 : Forces 13 101 12 [1,7,0,10,9,6,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step234867 : Forces 13 101 12 [1,7,11,10,9,6,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step330371 : Forces 13 101 13 [1,7,0,10,9,6,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330372 : Forces 13 101 13 [1,7,12,10,9,6,11,0,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step395149 : Forces 13 101 14 [1,7,0,10,9,6,11,12,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step395150 : Forces 13 101 14 [1,7,13,10,9,6,11,12,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step395151 : Forces 13 101 14 [1,7,0,10,9,6,11,12,4,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step330373 : Forces 13 101 13 [1,7,0,10,9,6,11,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step395149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395150⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330374 : Forces 13 101 13 [1,7,0,10,9,6,11,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step234868 : Forces 13 101 12 [1,7,0,10,9,6,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330373⟩, True.intro⟩, step330374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234869 : Forces 13 101 12 [1,7,0,10,9,6,0,11,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step234870 : Forces 13 101 12 [1,7,0,10,9,6,0,0,4,11,3,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step153457 : Forces 13 101 11 [1,7,0,10,9,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234867⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234868⟩, step234869⟩, True.intro⟩, step234870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234871 : Forces 13 101 12 [1,7,0,0,9,6,10,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step330375 : Forces 13 101 13 [1,7,11,0,9,6,10,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step395152 : Forces 13 101 14 [1,7,11,12,9,6,10,0,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step395153 : Forces 13 101 14 [1,7,11,12,9,6,10,13,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step395154 : Forces 13 101 14 [1,7,11,12,9,6,10,0,4,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step330376 : Forces 13 101 13 [1,7,11,12,9,6,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step395152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395153⟩, True.intro⟩, step395154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330377 : Forces 13 101 13 [1,7,11,0,9,6,10,12,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step330378 : Forces 13 101 13 [1,7,11,0,9,6,10,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step234872 : Forces 13 101 12 [1,7,11,0,9,6,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330376⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330377⟩, True.intro⟩, step330378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330379 : Forces 13 101 13 [1,7,0,11,9,6,10,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330380 : Forces 13 101 13 [1,7,12,11,9,6,10,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step330381 : Forces 13 101 13 [1,7,0,11,9,6,10,12,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step330382 : Forces 13 101 13 [1,7,0,11,9,6,10,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step234873 : Forces 13 101 12 [1,7,0,11,9,6,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330381⟩, True.intro⟩, step330382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234874 : Forces 13 101 12 [1,7,0,0,9,6,10,11,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step234875 : Forces 13 101 12 [1,7,0,0,9,6,10,0,4,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step153458 : Forces 13 101 11 [1,7,0,0,9,6,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234872⟩, step234873⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234874⟩, True.intro⟩, step234875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234876 : Forces 13 101 12 [1,7,0,0,9,6,0,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step330383 : Forces 13 101 13 [1,7,11,0,9,6,0,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step395155 : Forces 13 101 14 [1,7,11,12,9,6,0,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step395156 : Forces 13 101 14 [1,7,11,12,9,6,13,10,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step395157 : Forces 13 101 14 [1,7,11,12,9,6,0,10,4,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step330384 : Forces 13 101 13 [1,7,11,12,9,6,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step395155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395156⟩, True.intro⟩, True.intro⟩, step395157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330385 : Forces 13 101 13 [1,7,11,0,9,6,12,10,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step330386 : Forces 13 101 13 [1,7,11,0,9,6,0,10,4,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step234877 : Forces 13 101 12 [1,7,11,0,9,6,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330384⟩, True.intro⟩, True.intro⟩, step330385⟩, True.intro⟩, True.intro⟩, step330386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330387 : Forces 13 101 13 [1,7,0,11,9,6,0,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step330388 : Forces 13 101 13 [1,7,12,11,9,6,0,10,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step330389 : Forces 13 101 13 [1,7,0,11,9,6,12,10,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step330390 : Forces 13 101 13 [1,7,0,11,9,6,0,10,4,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step234878 : Forces 13 101 12 [1,7,0,11,9,6,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330388⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330389⟩, True.intro⟩, True.intro⟩, step330390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330391 : Forces 13 101 13 [1,7,0,0,9,6,11,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step395158 : Forces 13 101 14 [1,7,12,0,9,6,11,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step395159 : Forces 13 101 14 [1,7,12,13,9,6,11,10,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step395160 : Forces 13 101 14 [1,7,12,0,9,6,11,10,4,13,3,2] [] Required := by
  refine collision 0 3 8 11 20 ?_
  decide +kernel

theorem step330392 : Forces 13 101 13 [1,7,12,0,9,6,11,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step395158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395159⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330393 : Forces 13 101 13 [1,7,0,12,9,6,11,10,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step330394 : Forces 13 101 13 [1,7,0,0,9,6,11,10,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step234879 : Forces 13 101 12 [1,7,0,0,9,6,11,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330392⟩, step330393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234880 : Forces 13 101 12 [1,7,0,0,9,6,0,10,4,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step153459 : Forces 13 101 11 [1,7,0,0,9,6,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step234876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234877⟩, step234878⟩, True.intro⟩, True.intro⟩, step234879⟩, True.intro⟩, True.intro⟩, step234880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153460 : Forces 13 101 11 [1,7,0,0,9,6,0,0,4,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step90296 : Forces 13 101 10 [1,7,0,0,9,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153456⟩, step153457⟩, True.intro⟩, True.intro⟩, step153458⟩, step153459⟩, True.intro⟩, step153460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153461 : Forces 13 101 11 [1,7,0,0,0,6,9,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step234881 : Forces 13 101 12 [1,7,10,0,0,6,9,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step330395 : Forces 13 101 13 [1,7,10,11,0,6,9,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step330396 : Forces 13 101 13 [1,7,10,11,12,6,9,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step330397 : Forces 13 101 13 [1,7,10,11,0,6,9,12,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step330398 : Forces 13 101 13 [1,7,10,11,0,6,9,0,4,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step234882 : Forces 13 101 12 [1,7,10,11,0,6,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330396⟩, True.intro⟩, True.intro⟩, step330397⟩, True.intro⟩, step330398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234883 : Forces 13 101 12 [1,7,10,0,11,6,9,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step234884 : Forces 13 101 12 [1,7,10,0,0,6,9,11,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step234885 : Forces 13 101 12 [1,7,10,0,0,6,9,0,4,11,3,2] [] Required := by
  refine collision 0 3 8 11 18 ?_
  decide +kernel

theorem step153462 : Forces 13 101 11 [1,7,10,0,0,6,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234882⟩, step234883⟩, True.intro⟩, True.intro⟩, step234884⟩, True.intro⟩, step234885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234886 : Forces 13 101 12 [1,7,0,10,0,6,9,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step330399 : Forces 13 101 13 [1,7,11,10,0,6,9,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step330400 : Forces 13 101 13 [1,7,11,10,12,6,9,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step330401 : Forces 13 101 13 [1,7,11,10,0,6,9,12,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step330402 : Forces 13 101 13 [1,7,11,10,0,6,9,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step234887 : Forces 13 101 12 [1,7,11,10,0,6,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330400⟩, True.intro⟩, True.intro⟩, step330401⟩, True.intro⟩, step330402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330403 : Forces 13 101 13 [1,7,0,10,11,6,9,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step395161 : Forces 13 101 14 [1,7,12,10,11,6,9,0,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step395162 : Forces 13 101 14 [1,7,12,10,11,6,9,13,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step395163 : Forces 13 101 14 [1,7,12,10,11,6,9,0,4,13,3,2] [] Required := by
  refine collision 2 4 8 12 22 ?_
  decide +kernel

theorem step330404 : Forces 13 101 13 [1,7,12,10,11,6,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step395161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395162⟩, True.intro⟩, step395163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330405 : Forces 13 101 13 [1,7,0,10,11,6,9,12,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step330406 : Forces 13 101 13 [1,7,0,10,11,6,9,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step234888 : Forces 13 101 12 [1,7,0,10,11,6,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330405⟩, True.intro⟩, step330406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234889 : Forces 13 101 12 [1,7,0,10,0,6,9,11,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step234890 : Forces 13 101 12 [1,7,0,10,0,6,9,0,4,11,3,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step153463 : Forces 13 101 11 [1,7,0,10,0,6,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234887⟩, True.intro⟩, step234888⟩, True.intro⟩, True.intro⟩, step234889⟩, True.intro⟩, step234890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234891 : Forces 13 101 12 [1,7,0,0,10,6,9,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step330407 : Forces 13 101 13 [1,7,11,0,10,6,9,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step395164 : Forces 13 101 14 [1,7,11,12,10,6,9,0,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step395165 : Forces 13 101 14 [1,7,11,12,10,6,9,13,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step395166 : Forces 13 101 14 [1,7,11,12,10,6,9,0,4,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step330408 : Forces 13 101 13 [1,7,11,12,10,6,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step395164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395165⟩, True.intro⟩, step395166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330409 : Forces 13 101 13 [1,7,11,0,10,6,9,12,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step330410 : Forces 13 101 13 [1,7,11,0,10,6,9,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step234892 : Forces 13 101 12 [1,7,11,0,10,6,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330408⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330409⟩, True.intro⟩, step330410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330411 : Forces 13 101 13 [1,7,0,11,10,6,9,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step395167 : Forces 13 101 14 [1,7,12,11,10,6,9,0,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step428701 : Forces 13 101 15 [1,7,12,11,10,6,9,13,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step428702 : Forces 13 101 15 [1,7,12,11,10,6,9,13,4,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step395168 : Forces 13 101 14 [1,7,12,11,10,6,9,13,4,0,3,2] [] Required := by
  refine splitGap ?_ step428701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395169 : Forces 13 101 14 [1,7,12,11,10,6,9,0,4,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step330412 : Forces 13 101 13 [1,7,12,11,10,6,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step395167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395168⟩, True.intro⟩, step395169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330413 : Forces 13 101 13 [1,7,0,11,10,6,9,12,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step330414 : Forces 13 101 13 [1,7,0,11,10,6,9,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step234893 : Forces 13 101 12 [1,7,0,11,10,6,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330413⟩, True.intro⟩, step330414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234894 : Forces 13 101 12 [1,7,0,0,10,6,9,11,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step234895 : Forces 13 101 12 [1,7,0,0,10,6,9,0,4,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step153464 : Forces 13 101 11 [1,7,0,0,10,6,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234892⟩, step234893⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234894⟩, True.intro⟩, step234895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234896 : Forces 13 101 12 [1,7,0,0,0,6,9,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step234897 : Forces 13 101 12 [1,7,11,0,0,6,9,10,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step330415 : Forces 13 101 13 [1,7,0,11,0,6,9,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step330416 : Forces 13 101 13 [1,7,12,11,0,6,9,10,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step330417 : Forces 13 101 13 [1,7,0,11,12,6,9,10,4,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step330418 : Forces 13 101 13 [1,7,0,11,0,6,9,10,4,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step234898 : Forces 13 101 12 [1,7,0,11,0,6,9,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330416⟩, True.intro⟩, step330417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330419 : Forces 13 101 13 [1,7,0,0,11,6,9,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step330420 : Forces 13 101 13 [1,7,12,0,11,6,9,10,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step330421 : Forces 13 101 13 [1,7,0,12,11,6,9,10,4,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step330422 : Forces 13 101 13 [1,7,0,0,11,6,9,10,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step234899 : Forces 13 101 12 [1,7,0,0,11,6,9,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330420⟩, step330421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234900 : Forces 13 101 12 [1,7,0,0,0,6,9,10,4,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step153465 : Forces 13 101 11 [1,7,0,0,0,6,9,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step234896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234897⟩, step234898⟩, step234899⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153466 : Forces 13 101 11 [1,7,0,0,0,6,9,0,4,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step90297 : Forces 13 101 10 [1,7,0,0,0,6,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153462⟩, step153463⟩, step153464⟩, True.intro⟩, True.intro⟩, step153465⟩, True.intro⟩, step153466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153467 : Forces 13 101 11 [1,7,0,0,0,6,0,9,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step234901 : Forces 13 101 12 [1,7,10,0,0,6,0,9,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step330423 : Forces 13 101 13 [1,7,10,11,0,6,0,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step330424 : Forces 13 101 13 [1,7,10,11,12,6,0,9,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step330425 : Forces 13 101 13 [1,7,10,11,0,6,12,9,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step330426 : Forces 13 101 13 [1,7,10,11,0,6,0,9,4,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step234902 : Forces 13 101 12 [1,7,10,11,0,6,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step330423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330424⟩, True.intro⟩, step330425⟩, True.intro⟩, True.intro⟩, step330426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234903 : Forces 13 101 12 [1,7,10,0,11,6,0,9,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step234904 : Forces 13 101 12 [1,7,10,0,0,6,11,9,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step234905 : Forces 13 101 12 [1,7,10,0,0,6,0,9,4,11,3,2] [] Required := by
  refine collision 0 3 8 11 18 ?_
  decide +kernel

theorem step153468 : Forces 13 101 11 [1,7,10,0,0,6,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step234901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234902⟩, step234903⟩, True.intro⟩, step234904⟩, True.intro⟩, True.intro⟩, step234905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234906 : Forces 13 101 12 [1,7,0,10,0,6,0,9,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step330427 : Forces 13 101 13 [1,7,11,10,0,6,0,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step330428 : Forces 13 101 13 [1,7,11,10,12,6,0,9,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step330429 : Forces 13 101 13 [1,7,11,10,0,6,12,9,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step330430 : Forces 13 101 13 [1,7,11,10,0,6,0,9,4,12,3,2] [] Required := by
  refine collision 2 4 8 12 21 ?_
  decide +kernel

theorem step234907 : Forces 13 101 12 [1,7,11,10,0,6,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step330427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330428⟩, True.intro⟩, step330429⟩, True.intro⟩, True.intro⟩, step330430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330431 : Forces 13 101 13 [1,7,0,10,11,6,0,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step428703 : Forces 13 101 15 [1,7,12,10,11,6,0,9,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428704 : Forces 13 101 15 [1,7,12,10,11,6,14,9,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step428705 : Forces 13 101 15 [1,7,12,10,11,6,0,9,4,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step395170 : Forces 13 101 14 [1,7,12,10,11,6,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step428703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428704⟩, True.intro⟩, True.intro⟩, step428705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330432 : Forces 13 101 13 [1,7,12,10,11,6,0,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step395170
  decide +kernel

theorem step330433 : Forces 13 101 13 [1,7,0,10,11,6,12,9,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step330434 : Forces 13 101 13 [1,7,0,10,11,6,0,9,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step234908 : Forces 13 101 12 [1,7,0,10,11,6,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step330431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330432⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330433⟩, True.intro⟩, True.intro⟩, step330434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330435 : Forces 13 101 13 [1,7,0,10,0,6,11,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step330436 : Forces 13 101 13 [1,7,12,10,0,6,11,9,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step428706 : Forces 13 101 15 [1,7,0,10,12,6,11,9,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428707 : Forces 13 101 15 [1,7,14,10,12,6,11,9,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step428708 : Forces 13 101 15 [1,7,0,10,12,6,11,9,4,14,3,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step395171 : Forces 13 101 14 [1,7,0,10,12,6,11,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step428706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428707⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330437 : Forces 13 101 13 [1,7,0,10,12,6,11,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step395171
  decide +kernel

theorem step330438 : Forces 13 101 13 [1,7,0,10,0,6,11,9,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step234909 : Forces 13 101 12 [1,7,0,10,0,6,11,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step330435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330436⟩, True.intro⟩, step330437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234910 : Forces 13 101 12 [1,7,0,10,0,6,0,9,4,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step153469 : Forces 13 101 11 [1,7,0,10,0,6,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step234906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234907⟩, True.intro⟩, step234908⟩, True.intro⟩, step234909⟩, True.intro⟩, True.intro⟩, step234910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234911 : Forces 13 101 12 [1,7,0,0,10,6,0,9,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step330439 : Forces 13 101 13 [1,7,11,0,10,6,0,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step428709 : Forces 13 101 15 [1,7,11,12,10,6,0,9,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428710 : Forces 13 101 15 [1,7,11,12,10,6,14,9,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step428711 : Forces 13 101 15 [1,7,11,12,10,6,0,9,4,14,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step395172 : Forces 13 101 14 [1,7,11,12,10,6,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step428709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428710⟩, True.intro⟩, True.intro⟩, step428711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330440 : Forces 13 101 13 [1,7,11,12,10,6,0,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step395172
  decide +kernel

theorem step330441 : Forces 13 101 13 [1,7,11,0,10,6,12,9,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step330442 : Forces 13 101 13 [1,7,11,0,10,6,0,9,4,12,3,2] [] Required := by
  refine collision 0 3 8 11 19 ?_
  decide +kernel

theorem step234912 : Forces 13 101 12 [1,7,11,0,10,6,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step330439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330440⟩, True.intro⟩, True.intro⟩, step330441⟩, True.intro⟩, True.intro⟩, step330442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330443 : Forces 13 101 13 [1,7,0,11,10,6,0,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step428712 : Forces 13 101 15 [1,7,12,11,10,6,0,9,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428713 : Forces 13 101 15 [1,7,12,11,10,6,14,9,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step428714 : Forces 13 101 15 [1,7,12,11,10,6,0,9,4,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step395173 : Forces 13 101 14 [1,7,12,11,10,6,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step428712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428713⟩, True.intro⟩, True.intro⟩, step428714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330444 : Forces 13 101 13 [1,7,12,11,10,6,0,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step395173
  decide +kernel

theorem step330445 : Forces 13 101 13 [1,7,0,11,10,6,12,9,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step330446 : Forces 13 101 13 [1,7,0,11,10,6,0,9,4,12,3,2] [] Required := by
  refine collision 3 5 8 12 21 ?_
  decide +kernel

theorem step234913 : Forces 13 101 12 [1,7,0,11,10,6,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step330443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330444⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330445⟩, True.intro⟩, True.intro⟩, step330446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330447 : Forces 13 101 13 [1,7,0,0,10,6,11,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step330448 : Forces 13 101 13 [1,7,12,0,10,6,11,9,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step428715 : Forces 13 101 15 [1,7,0,12,10,6,11,9,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428716 : Forces 13 101 15 [1,7,14,12,10,6,11,9,4,0,3,2] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step428717 : Forces 13 101 15 [1,7,0,12,10,6,11,9,4,14,3,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step395174 : Forces 13 101 14 [1,7,0,12,10,6,11,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step428715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330449 : Forces 13 101 13 [1,7,0,12,10,6,11,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step395174
  decide +kernel

theorem step330450 : Forces 13 101 13 [1,7,0,0,10,6,11,9,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step234914 : Forces 13 101 12 [1,7,0,0,10,6,11,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step330447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330448⟩, step330449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234915 : Forces 13 101 12 [1,7,0,0,10,6,0,9,4,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step153470 : Forces 13 101 11 [1,7,0,0,10,6,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step234911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234912⟩, step234913⟩, True.intro⟩, True.intro⟩, step234914⟩, True.intro⟩, True.intro⟩, step234915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234916 : Forces 13 101 12 [1,7,0,0,0,6,10,9,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step234917 : Forces 13 101 12 [1,7,11,0,0,6,10,9,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step330451 : Forces 13 101 13 [1,7,0,11,0,6,10,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step330452 : Forces 13 101 13 [1,7,12,11,0,6,10,9,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step330453 : Forces 13 101 13 [1,7,0,11,12,6,10,9,4,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step330454 : Forces 13 101 13 [1,7,0,11,0,6,10,9,4,12,3,2] [] Required := by
  refine collision 6 8 8 11 19 ?_
  decide +kernel

theorem step234918 : Forces 13 101 12 [1,7,0,11,0,6,10,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step330451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330452⟩, True.intro⟩, step330453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330455 : Forces 13 101 13 [1,7,0,0,11,6,10,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step330456 : Forces 13 101 13 [1,7,12,0,11,6,10,9,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step330457 : Forces 13 101 13 [1,7,0,12,11,6,10,9,4,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step330458 : Forces 13 101 13 [1,7,0,0,11,6,10,9,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step234919 : Forces 13 101 12 [1,7,0,0,11,6,10,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step330455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330456⟩, step330457⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234920 : Forces 13 101 12 [1,7,0,0,0,6,10,9,4,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step153471 : Forces 13 101 11 [1,7,0,0,0,6,10,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step234916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234917⟩, step234918⟩, step234919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153472 : Forces 13 101 11 [1,7,0,0,0,6,0,9,4,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step90298 : Forces 13 101 10 [1,7,0,0,0,6,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step153467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153468⟩, step153469⟩, step153470⟩, True.intro⟩, step153471⟩, True.intro⟩, True.intro⟩, step153472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90299 : Forces 13 101 10 [1,7,0,0,0,6,0,0,4,9,3,2] [] Required := by
  refine priced 3 [(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step43412 : Forces 13 101 9 [1,7,0,0,0,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90294⟩, step90295⟩, step90296⟩, True.intro⟩, step90297⟩, step90298⟩, True.intro⟩, step90299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19384 : Forces 13 101 8 [1,7,0,0,0,6,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step43412
  decide +kernel

end Pure13L101
