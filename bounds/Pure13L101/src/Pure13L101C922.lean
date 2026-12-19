import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33014 : Forces 13 101 9 [1,3,7,0,0,0,0,5,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a278a41852082902),(1,p 0xc98b51925282689e68841842082102),(1,p 0xc98b51325282279a2908)] ?_
  decide +kernel

theorem step33015 : Forces 13 101 9 [1,3,7,8,0,0,0,5,0,6,0,2] [] Required := by
  refine priced 40 [(3,p 0x64c5a8a94941344d18a40a51852882942),(2,p 0xc98b51529282689a2948),(3,p 0xc98b51325282279a2948),(2,p 0xc98b5132528227962948)] ?_
  decide +kernel

theorem step70809 : Forces 13 101 10 [1,3,7,0,8,0,0,5,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step70810 : Forces 13 101 10 [1,3,7,9,8,0,0,5,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step293790 : Forces 13 101 13 [1,3,7,0,8,9,0,5,0,6,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step293791 : Forces 13 101 13 [1,3,7,12,8,9,0,5,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step293792 : Forces 13 101 13 [1,3,7,0,8,9,12,5,0,6,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step293793 : Forces 13 101 13 [1,3,7,0,8,9,0,5,12,6,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step372177 : Forces 13 101 14 [1,3,7,0,8,9,0,5,0,6,12,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step372178 : Forces 13 101 14 [1,3,7,13,8,9,0,5,0,6,12,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step372179 : Forces 13 101 14 [1,3,7,0,8,9,13,5,0,6,12,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step372180 : Forces 13 101 14 [1,3,7,0,8,9,0,5,13,6,12,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step293794 : Forces 13 101 13 [1,3,7,0,8,9,0,5,0,6,12,2] [] Required := by
  refine splitGap ?_ step372177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step372178⟩, True.intro⟩, True.intro⟩, step372179⟩, True.intro⟩, step372180⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203006 : Forces 13 101 12 [1,3,7,0,8,9,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step293790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step293791⟩, True.intro⟩, True.intro⟩, step293792⟩, True.intro⟩, step293793⟩, True.intro⟩, step293794⟩, True.intro⟩
  decide +kernel

theorem step128553 : Forces 13 101 11 [1,3,7,0,8,9,0,5,0,6,0,2] [] Required := by
  refine advance 0 3 ?_ step203006
  decide +kernel

theorem step70811 : Forces 13 101 10 [1,3,7,0,8,9,0,5,0,6,0,2] [] Required := by
  refine advance 1 3 ?_ step128553
  decide +kernel

theorem step293795 : Forces 13 101 13 [1,3,7,0,8,0,9,5,0,6,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step293796 : Forces 13 101 13 [1,3,7,12,8,0,9,5,0,6,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a324a50252722398a),(1,p 0x19316a2a4a50252722398a)] ?_
  decide +kernel

theorem step372181 : Forces 13 101 14 [1,3,7,0,8,12,9,5,0,6,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step372182 : Forces 13 101 14 [1,3,7,13,8,12,9,5,0,6,0,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step372183 : Forces 13 101 14 [1,3,7,0,8,12,9,5,13,6,0,2] [] Required := by
  refine priced 9 [(1,p 0x19316a18b48c5a068a41852082902),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step372184 : Forces 13 101 14 [1,3,7,0,8,12,9,5,0,6,13,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step293797 : Forces 13 101 13 [1,3,7,0,8,12,9,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step372181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step372182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372183⟩, True.intro⟩, step372184⟩, True.intro⟩
  decide +kernel

theorem step293798 : Forces 13 101 13 [1,3,7,0,8,0,9,5,12,6,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d244831458a41842082102)] ?_
  decide +kernel

theorem step293799 : Forces 13 101 13 [1,3,7,0,8,0,9,5,0,6,12,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step203007 : Forces 13 101 12 [1,3,7,0,8,0,9,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step293795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step293796⟩, True.intro⟩, step293797⟩, True.intro⟩, True.intro⟩, step293798⟩, True.intro⟩, step293799⟩, True.intro⟩
  decide +kernel

theorem step128554 : Forces 13 101 11 [1,3,7,0,8,0,9,5,0,6,0,2] [] Required := by
  refine advance 0 3 ?_ step203007
  decide +kernel

theorem step70812 : Forces 13 101 10 [1,3,7,0,8,0,9,5,0,6,0,2] [] Required := by
  refine advance 1 3 ?_ step128554
  decide +kernel

theorem step70813 : Forces 13 101 10 [1,3,7,0,8,0,0,5,9,6,0,2] [] Required := by
  refine priced 10003 [(1053,p 0x3262d4316918b4154c831468a41852082902),(526,p 0xc96b50f3463142108),(526,p 0x318c)] ?_
  decide +kernel

theorem step70814 : Forces 13 101 10 [1,3,7,0,8,0,0,5,0,6,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step33016 : Forces 13 101 9 [1,3,7,0,8,0,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step70809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70810⟩, True.intro⟩, step70811⟩, step70812⟩, True.intro⟩, step70813⟩, True.intro⟩, step70814⟩, True.intro⟩
  decide +kernel

theorem step70815 : Forces 13 101 10 [1,3,7,0,0,8,0,5,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step70816 : Forces 13 101 10 [1,3,7,9,0,8,0,5,0,6,0,2] [] Required := by
  refine priced 10000 [(294,p 0x3262d464c4a0a94731120a40c51862883142),(294,p 0xc98b51929282641cc3462902946),(294,p 0x64c5a8a94941320e61a2948),(294,p 0x64c5a8a9494111ce61a2948),(883,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step293800 : Forces 13 101 13 [1,3,7,0,9,8,0,5,0,6,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step293801 : Forces 13 101 13 [1,3,7,12,9,8,0,5,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step293802 : Forces 13 101 13 [1,3,7,0,9,8,12,5,0,6,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step293803 : Forces 13 101 13 [1,3,7,0,9,8,0,5,12,6,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step372185 : Forces 13 101 14 [1,3,7,0,9,8,0,5,0,6,12,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step372186 : Forces 13 101 14 [1,3,7,13,9,8,0,5,0,6,12,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step372187 : Forces 13 101 14 [1,3,7,0,9,8,13,5,0,6,12,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step372188 : Forces 13 101 14 [1,3,7,0,9,8,0,5,13,6,12,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step293804 : Forces 13 101 13 [1,3,7,0,9,8,0,5,0,6,12,2] [] Required := by
  refine splitGap ?_ step372185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step372186⟩, True.intro⟩, True.intro⟩, step372187⟩, True.intro⟩, step372188⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203008 : Forces 13 101 12 [1,3,7,0,9,8,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step293800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step293801⟩, True.intro⟩, True.intro⟩, step293802⟩, True.intro⟩, step293803⟩, True.intro⟩, step293804⟩, True.intro⟩
  decide +kernel

theorem step128555 : Forces 13 101 11 [1,3,7,0,9,8,0,5,0,6,0,2] [] Required := by
  refine advance 0 3 ?_ step203008
  decide +kernel

theorem step70817 : Forces 13 101 10 [1,3,7,0,9,8,0,5,0,6,0,2] [] Required := by
  refine advance 1 3 ?_ step128555
  decide +kernel

theorem step70818 : Forces 13 101 10 [1,3,7,0,0,8,9,5,0,6,0,2] [] Required := by
  refine priced 16 [(1,p 0x19316a2a525025272258841842082102),(2,p 0xc98b51529281e58841842082102),(1,p 0xc98b51525281e2108)] ?_
  decide +kernel

theorem step70819 : Forces 13 101 10 [1,3,7,0,0,8,0,5,9,6,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d4316918b41528e62268c41862083102),(2,p 0x3262d44473986922106)] ?_
  decide +kernel

theorem step70820 : Forces 13 101 10 [1,3,7,0,0,8,0,5,0,6,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step33017 : Forces 13 101 9 [1,3,7,0,0,8,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step70815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70816⟩, step70817⟩, True.intro⟩, step70818⟩, True.intro⟩, step70819⟩, True.intro⟩, step70820⟩, True.intro⟩
  decide +kernel

theorem step70821 : Forces 13 101 10 [1,3,7,0,0,0,8,5,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a278a41852082902),(1,p 0x64c5a8c92940949c89e68841842082102),(1,p 0x3262d44c94a079a2908)] ?_
  decide +kernel

theorem step70822 : Forces 13 101 10 [1,3,7,9,0,0,8,5,0,6,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d464a4a0524e4cf18a40a51852882942),(238,p 0x64c5a8a94940949c89a2948),(1191,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step293805 : Forces 13 101 13 [1,3,7,0,9,0,8,5,0,6,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step293806 : Forces 13 101 13 [1,3,7,12,9,0,8,5,0,6,0,2] [] Required := by
  refine priced 10004 [(313,p 0x3262d464a4a0524e4483143188),(937,p 0x3262d454a4a0524e4483143188),(313,p 0x19316a2a5250292722318a)] ?_
  decide +kernel

theorem step293807 : Forces 13 101 13 [1,3,7,0,9,12,8,5,0,6,0,2] [] Required := by
  refine priced 5 [(1,p 0x64c5a8a94940949c58841842082102),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step293808 : Forces 13 101 13 [1,3,7,0,9,0,8,5,12,6,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d244831458a41842082102)] ?_
  decide +kernel

theorem step293809 : Forces 13 101 13 [1,3,7,0,9,0,8,5,0,6,12,2] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step203009 : Forces 13 101 12 [1,3,7,0,9,0,8,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step293805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step293806⟩, True.intro⟩, step293807⟩, True.intro⟩, True.intro⟩, step293808⟩, True.intro⟩, step293809⟩, True.intro⟩
  decide +kernel

theorem step128556 : Forces 13 101 11 [1,3,7,0,9,0,8,5,0,6,0,2] [] Required := by
  refine advance 0 3 ?_ step203009
  decide +kernel

theorem step70823 : Forces 13 101 10 [1,3,7,0,9,0,8,5,0,6,0,2] [] Required := by
  refine advance 1 3 ?_ step128556
  decide +kernel

theorem step70824 : Forces 13 101 10 [1,3,7,0,0,9,8,5,0,6,0,2] [] Required := by
  refine priced 16 [(1,p 0x19316a2a525025272258841842082102),(2,p 0xc98b51529281e58841842082102),(1,p 0xc98b51525281e2108)] ?_
  decide +kernel

theorem step70825 : Forces 13 101 10 [1,3,7,0,0,0,8,5,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a278a41852082902),(1,p 0xc98b50c5a489e68841842082102),(1,p 0x64c5a879a2908)] ?_
  decide +kernel

theorem step70826 : Forces 13 101 10 [1,3,7,0,0,0,8,5,0,6,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step33018 : Forces 13 101 9 [1,3,7,0,0,0,8,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step70821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70822⟩, step70823⟩, step70824⟩, True.intro⟩, True.intro⟩, step70825⟩, True.intro⟩, step70826⟩, True.intro⟩
  decide +kernel

theorem step33019 : Forces 13 101 9 [1,3,7,0,0,0,0,5,8,6,0,2] [] Required := by
  refine priced 10004 [(732,p 0x64c5a862d231682aaa668a41852082902),(244,p 0x3262d431692689e68841842082102),(244,p 0x3262d42d692269a58841842082102),(731,p 0xc5ac6962108)] ?_
  decide +kernel

theorem step33020 : Forces 13 101 9 [1,3,7,0,0,0,0,5,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step14620 : Forces 13 101 8 [1,3,7,0,0,0,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step33014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step33015⟩, step33016⟩, step33017⟩, step33018⟩, True.intro⟩, step33019⟩, True.intro⟩, step33020⟩, True.intro⟩
  decide +kernel

theorem step33021 : Forces 13 101 9 [1,3,0,7,0,0,0,5,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step33022 : Forces 13 101 9 [1,3,8,7,0,0,0,5,0,6,0,2] [] Required := by
  refine priced 40 [(3,p 0x64c5a8a94941344d18a40a51852882942),(2,p 0xc98b51529282689a2948),(3,p 0xc98b51325282279a2948),(2,p 0xc98b5132528227962948)] ?_
  decide +kernel

theorem step70827 : Forces 13 101 10 [1,3,0,7,8,0,0,5,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step70828 : Forces 13 101 10 [1,3,9,7,8,0,0,5,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step128557 : Forces 13 101 11 [1,3,0,7,8,9,0,5,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step128558 : Forces 13 101 11 [1,3,10,7,8,9,0,5,0,6,0,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step128559 : Forces 13 101 11 [1,3,0,7,8,9,10,5,0,6,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step128560 : Forces 13 101 11 [1,3,0,7,8,9,0,5,10,6,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step203010 : Forces 13 101 12 [1,3,0,7,8,9,0,5,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step203011 : Forces 13 101 12 [1,3,11,7,8,9,0,5,0,6,10,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step203012 : Forces 13 101 12 [1,3,0,7,8,9,11,5,0,6,10,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step203013 : Forces 13 101 12 [1,3,0,7,8,9,0,5,11,6,10,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step128561 : Forces 13 101 11 [1,3,0,7,8,9,0,5,0,6,10,2] [] Required := by
  refine splitGap ?_ step203010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203011⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203012⟩, True.intro⟩, step203013⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70829 : Forces 13 101 10 [1,3,0,7,8,9,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step128557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128558⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128559⟩, True.intro⟩, step128560⟩, True.intro⟩, step128561⟩, True.intro⟩
  decide +kernel

theorem step128562 : Forces 13 101 11 [1,3,0,7,8,0,9,5,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step128563 : Forces 13 101 11 [1,3,10,7,8,0,9,5,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step203014 : Forces 13 101 12 [1,3,0,7,8,10,9,5,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step203015 : Forces 13 101 12 [1,3,11,7,8,10,9,5,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step203016 : Forces 13 101 12 [1,3,0,7,8,10,9,5,11,6,0,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step203017 : Forces 13 101 12 [1,3,0,7,8,10,9,5,0,6,11,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step128564 : Forces 13 101 11 [1,3,0,7,8,10,9,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step203014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203016⟩, True.intro⟩, step203017⟩, True.intro⟩
  decide +kernel

theorem step128565 : Forces 13 101 11 [1,3,0,7,8,0,9,5,10,6,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step203018 : Forces 13 101 12 [1,3,0,7,8,0,9,5,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step203019 : Forces 13 101 12 [1,3,11,7,8,0,9,5,0,6,10,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step372189 : Forces 13 101 14 [1,3,0,7,8,11,9,5,0,6,10,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step372190 : Forces 13 101 14 [1,3,13,7,8,11,9,5,0,6,10,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step372191 : Forces 13 101 14 [1,3,0,7,8,11,9,5,13,6,10,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step293810 : Forces 13 101 13 [1,3,0,7,8,11,9,5,0,6,10,2] [] Required := by
  refine splitGap ?_ step372189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372191⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203020 : Forces 13 101 12 [1,3,0,7,8,11,9,5,0,6,10,2] [] Required := by
  refine advance 10 12 ?_ step293810
  decide +kernel

theorem step203021 : Forces 13 101 12 [1,3,0,7,8,0,9,5,11,6,10,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step128566 : Forces 13 101 11 [1,3,0,7,8,0,9,5,0,6,10,2] [] Required := by
  refine splitGap ?_ step203018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203019⟩, True.intro⟩, True.intro⟩, step203020⟩, True.intro⟩, True.intro⟩, step203021⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70830 : Forces 13 101 10 [1,3,0,7,8,0,9,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step128562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128563⟩, True.intro⟩, True.intro⟩, step128564⟩, True.intro⟩, True.intro⟩, step128565⟩, True.intro⟩, step128566⟩, True.intro⟩
  decide +kernel

theorem step70831 : Forces 13 101 10 [1,3,0,7,8,0,0,5,9,6,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step70832 : Forces 13 101 10 [1,3,0,7,8,0,0,5,0,6,9,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step33023 : Forces 13 101 9 [1,3,0,7,8,0,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step70827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70828⟩, True.intro⟩, True.intro⟩, step70829⟩, step70830⟩, True.intro⟩, step70831⟩, True.intro⟩, step70832⟩, True.intro⟩
  decide +kernel

theorem step70833 : Forces 13 101 10 [1,3,0,7,0,8,0,5,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step70834 : Forces 13 101 10 [1,3,9,7,0,8,0,5,0,6,0,2] [] Required := by
  refine priced 10000 [(294,p 0x3262d464c4a0a94731120a40c51862883142),(294,p 0xc98b51929282641cc3462902946),(294,p 0x64c5a8a94941320e61a2948),(294,p 0x64c5a8a9494111ce61a2948),(883,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step128567 : Forces 13 101 11 [1,3,0,7,9,8,0,5,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step128568 : Forces 13 101 11 [1,3,10,7,9,8,0,5,0,6,0,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step203022 : Forces 13 101 12 [1,3,0,7,9,8,10,5,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step203023 : Forces 13 101 12 [1,3,11,7,9,8,10,5,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step203024 : Forces 13 101 12 [1,3,0,7,9,8,10,5,11,6,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step203025 : Forces 13 101 12 [1,3,0,7,9,8,10,5,0,6,11,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step128569 : Forces 13 101 11 [1,3,0,7,9,8,10,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step203022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203023⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203024⟩, True.intro⟩, step203025⟩, True.intro⟩
  decide +kernel

theorem step128570 : Forces 13 101 11 [1,3,0,7,9,8,0,5,10,6,0,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step128571 : Forces 13 101 11 [1,3,0,7,9,8,0,5,0,6,10,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step70835 : Forces 13 101 10 [1,3,0,7,9,8,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step128567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128568⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128569⟩, True.intro⟩, step128570⟩, True.intro⟩, step128571⟩, True.intro⟩
  decide +kernel

theorem step128572 : Forces 13 101 11 [1,3,0,7,0,8,9,5,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step128573 : Forces 13 101 11 [1,3,10,7,0,8,9,5,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step128574 : Forces 13 101 11 [1,3,0,7,10,8,9,5,0,6,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step128575 : Forces 13 101 11 [1,3,0,7,0,8,9,5,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step203026 : Forces 13 101 12 [1,3,0,7,0,8,9,5,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step203027 : Forces 13 101 12 [1,3,11,7,0,8,9,5,0,6,10,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step203028 : Forces 13 101 12 [1,3,0,7,11,8,9,5,0,6,10,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step203029 : Forces 13 101 12 [1,3,0,7,0,8,9,5,11,6,10,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step128576 : Forces 13 101 11 [1,3,0,7,0,8,9,5,0,6,10,2] [] Required := by
  refine splitGap ?_ step203026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203027⟩, True.intro⟩, step203028⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203029⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70836 : Forces 13 101 10 [1,3,0,7,0,8,9,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step128572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128573⟩, True.intro⟩, step128574⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128575⟩, True.intro⟩, step128576⟩, True.intro⟩
  decide +kernel

theorem step70837 : Forces 13 101 10 [1,3,0,7,0,8,0,5,9,6,0,2] [] Required := by
  refine priced 40 [(1,p 0x3262d4316918b41528e622394834618830c2),(1,p 0x3262d4316918b41528e622394834518828c2),(3,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step128577 : Forces 13 101 11 [1,3,0,7,0,8,0,5,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step128578 : Forces 13 101 11 [1,3,10,7,0,8,0,5,0,6,9,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step128579 : Forces 13 101 11 [1,3,0,7,10,8,0,5,0,6,9,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step128580 : Forces 13 101 11 [1,3,0,7,0,8,10,5,0,6,9,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step128581 : Forces 13 101 11 [1,3,0,7,0,8,0,5,10,6,9,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step70838 : Forces 13 101 10 [1,3,0,7,0,8,0,5,0,6,9,2] [] Required := by
  refine splitGap ?_ step128577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128578⟩, True.intro⟩, step128579⟩, True.intro⟩, step128580⟩, True.intro⟩, step128581⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33024 : Forces 13 101 9 [1,3,0,7,0,8,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step70833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70834⟩, True.intro⟩, step70835⟩, True.intro⟩, step70836⟩, True.intro⟩, step70837⟩, True.intro⟩, step70838⟩, True.intro⟩
  decide +kernel

theorem step70839 : Forces 13 101 10 [1,3,0,7,0,0,8,5,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step70840 : Forces 13 101 10 [1,3,9,7,0,0,8,5,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step128582 : Forces 13 101 11 [1,3,0,7,9,0,8,5,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step128583 : Forces 13 101 11 [1,3,10,7,9,0,8,5,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step203030 : Forces 13 101 12 [1,3,0,7,9,10,8,5,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step203031 : Forces 13 101 12 [1,3,11,7,9,10,8,5,0,6,0,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step203032 : Forces 13 101 12 [1,3,0,7,9,10,8,5,11,6,0,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step203033 : Forces 13 101 12 [1,3,0,7,9,10,8,5,0,6,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step128584 : Forces 13 101 11 [1,3,0,7,9,10,8,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step203030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203032⟩, True.intro⟩, step203033⟩, True.intro⟩
  decide +kernel

theorem step128585 : Forces 13 101 11 [1,3,0,7,9,0,8,5,10,6,0,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step128586 : Forces 13 101 11 [1,3,0,7,9,0,8,5,0,6,10,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step70841 : Forces 13 101 10 [1,3,0,7,9,0,8,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step128582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128583⟩, True.intro⟩, True.intro⟩, step128584⟩, True.intro⟩, True.intro⟩, step128585⟩, True.intro⟩, step128586⟩, True.intro⟩
  decide +kernel

theorem step128587 : Forces 13 101 11 [1,3,0,7,0,9,8,5,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step128588 : Forces 13 101 11 [1,3,10,7,0,9,8,5,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step128589 : Forces 13 101 11 [1,3,0,7,10,9,8,5,0,6,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step128590 : Forces 13 101 11 [1,3,0,7,0,9,8,5,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step203034 : Forces 13 101 12 [1,3,0,7,0,9,8,5,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step203035 : Forces 13 101 12 [1,3,11,7,0,9,8,5,0,6,10,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step203036 : Forces 13 101 12 [1,3,0,7,11,9,8,5,0,6,10,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step203037 : Forces 13 101 12 [1,3,0,7,0,9,8,5,11,6,10,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step128591 : Forces 13 101 11 [1,3,0,7,0,9,8,5,0,6,10,2] [] Required := by
  refine splitGap ?_ step203034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203035⟩, True.intro⟩, step203036⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70842 : Forces 13 101 10 [1,3,0,7,0,9,8,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step128587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128588⟩, True.intro⟩, step128589⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128590⟩, True.intro⟩, step128591⟩, True.intro⟩
  decide +kernel

theorem step70843 : Forces 13 101 10 [1,3,0,7,0,0,8,5,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step128592 : Forces 13 101 11 [1,3,0,7,0,0,8,5,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step128593 : Forces 13 101 11 [1,3,10,7,0,0,8,5,0,6,9,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step128594 : Forces 13 101 11 [1,3,0,7,10,0,8,5,0,6,9,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step293811 : Forces 13 101 13 [1,3,0,7,0,10,8,5,0,6,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step293812 : Forces 13 101 13 [1,3,12,7,0,10,8,5,0,6,9,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step415673 : Forces 13 101 15 [1,3,0,7,12,10,8,5,0,6,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415674 : Forces 13 101 15 [1,3,14,7,12,10,8,5,0,6,9,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step415675 : Forces 13 101 15 [1,3,0,7,12,10,8,5,14,6,9,2] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step372192 : Forces 13 101 14 [1,3,0,7,12,10,8,5,0,6,9,2] [] Required := by
  refine splitGap ?_ step415673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415674⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415675⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293813 : Forces 13 101 13 [1,3,0,7,12,10,8,5,0,6,9,2] [] Required := by
  refine advance 6 8 ?_ step372192
  decide +kernel

theorem step293814 : Forces 13 101 13 [1,3,0,7,0,10,8,5,12,6,9,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step203038 : Forces 13 101 12 [1,3,0,7,0,10,8,5,0,6,9,2] [] Required := by
  refine splitGap ?_ step293811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293812⟩, True.intro⟩, step293813⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128595 : Forces 13 101 11 [1,3,0,7,0,10,8,5,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step203038
  decide +kernel

theorem step128596 : Forces 13 101 11 [1,3,0,7,0,0,8,5,10,6,9,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step70844 : Forces 13 101 10 [1,3,0,7,0,0,8,5,0,6,9,2] [] Required := by
  refine splitGap ?_ step128592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128593⟩, True.intro⟩, step128594⟩, step128595⟩, True.intro⟩, True.intro⟩, step128596⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33025 : Forces 13 101 9 [1,3,0,7,0,0,8,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step70839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70840⟩, True.intro⟩, step70841⟩, step70842⟩, True.intro⟩, True.intro⟩, step70843⟩, True.intro⟩, step70844⟩, True.intro⟩
  decide +kernel

theorem step33026 : Forces 13 101 9 [1,3,0,7,0,0,0,5,8,6,0,2] [] Required := by
  refine priced 40 [(1,p 0x64c5a862d231682a9a239482c518828c2),(2,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x64c5a862d231682699e31482c418820c2),(1,p 0x64c5a862d231682689a314824418820c2)] ?_
  decide +kernel

theorem step70845 : Forces 13 101 10 [1,3,0,7,0,0,0,5,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step70846 : Forces 13 101 10 [1,3,9,7,0,0,0,5,0,6,8,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step70847 : Forces 13 101 10 [1,3,0,7,9,0,0,5,0,6,8,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step203039 : Forces 13 101 12 [1,3,0,7,0,9,0,5,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step203040 : Forces 13 101 12 [1,3,11,7,0,9,0,5,0,6,8,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step293815 : Forces 13 101 13 [1,3,0,7,11,9,0,5,0,6,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step293816 : Forces 13 101 13 [1,3,12,7,11,9,0,5,0,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step372193 : Forces 13 101 14 [1,3,0,7,11,9,12,5,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step372194 : Forces 13 101 14 [1,3,13,7,11,9,12,5,0,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step372195 : Forces 13 101 14 [1,3,0,7,11,9,12,5,13,6,8,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step293817 : Forces 13 101 13 [1,3,0,7,11,9,12,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step372193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372195⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293818 : Forces 13 101 13 [1,3,0,7,11,9,0,5,12,6,8,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step203041 : Forces 13 101 12 [1,3,0,7,11,9,0,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step293815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293816⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293817⟩, True.intro⟩, step293818⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203042 : Forces 13 101 12 [1,3,0,7,0,9,11,5,0,6,8,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step203043 : Forces 13 101 12 [1,3,0,7,0,9,0,5,11,6,8,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step128597 : Forces 13 101 11 [1,3,0,7,0,9,0,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step203039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203040⟩, True.intro⟩, step203041⟩, True.intro⟩, step203042⟩, True.intro⟩, step203043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70848 : Forces 13 101 10 [1,3,0,7,0,9,0,5,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step128597
  decide +kernel

theorem step70849 : Forces 13 101 10 [1,3,0,7,0,0,9,5,0,6,8,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step70850 : Forces 13 101 10 [1,3,0,7,0,0,0,5,9,6,8,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step33027 : Forces 13 101 9 [1,3,0,7,0,0,0,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step70845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70846⟩, True.intro⟩, step70847⟩, step70848⟩, step70849⟩, True.intro⟩, step70850⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14621 : Forces 13 101 8 [1,3,0,7,0,0,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step33021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33022⟩, True.intro⟩, step33023⟩, step33024⟩, step33025⟩, True.intro⟩, step33026⟩, True.intro⟩, step33027⟩, True.intro⟩
  decide +kernel

end Pure13L101
