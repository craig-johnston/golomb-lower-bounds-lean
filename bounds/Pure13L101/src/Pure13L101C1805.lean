import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45011 : Forces 13 101 9 [2,1,0,0,0,7,0,5,0,6,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step45012 : Forces 13 101 9 [2,1,8,0,0,7,0,5,0,6,0,4] [] Required := by
  refine priced 10000 [(339,p 0x64c5a8c98941528e62678c41862083102),(1017,p 0x64c5a8a94941120e61a58841842082102),(508,p 0x64c5a8a9294111ce61a2108),(339,p 0x16b58739c294a),(848,p 0xb5ac294a)] ?_
  decide +kernel

theorem step92777 : Forces 13 101 10 [2,1,0,8,0,7,0,5,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step92778 : Forces 13 101 10 [2,1,9,8,0,7,0,5,0,6,0,4] [] Required := by
  refine priced 10001 [(411,p 0x3262d464c4a0a92731118a40c51852882942),(222,p 0x3262d464c4a0992731118a40c51852882942),(126,p 0x3262d464b4a0990731118a40a51852882942),(159,p 0x3262d45ca4a0990731114a40a51852882942),(601,p 0x19316a264a50448398314a),(32,p 0x64c5a8992940839c294a),(31,p 0x316b12948839c294a),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step92779 : Forces 13 101 10 [2,1,0,8,9,7,0,5,0,6,0,4] [] Required := by
  refine priced 13 [(1,p 0x3262d464c4a0a94730939441c834618830c2)] ?_
  decide +kernel

theorem step92780 : Forces 13 101 10 [2,1,0,8,0,7,9,5,0,6,0,4] [] Required := by
  refine priced 10003 [(533,p 0x3262d464c4a05a4e292622414834618830c2),(134,p 0x3262d464c4a0524e25262239482c518828c2),(400,p 0xc98b51529281a294824418820c2)] ?_
  decide +kernel

theorem step92781 : Forces 13 101 10 [2,1,0,8,0,7,0,5,9,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step155887 : Forces 13 101 11 [2,1,0,8,0,7,0,5,0,6,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step155888 : Forces 13 101 11 [2,1,10,8,0,7,0,5,0,6,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step155889 : Forces 13 101 11 [2,1,0,8,10,7,0,5,0,6,9,4] [] Required := by
  refine priced 9997 [(417,p 0x64c4a0b92730939441c834618830c2),(416,p 0x64c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step155890 : Forces 13 101 11 [2,1,0,8,0,7,10,5,0,6,9,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step155891 : Forces 13 101 11 [2,1,0,8,0,7,0,5,10,6,9,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step92782 : Forces 13 101 10 [2,1,0,8,0,7,0,5,0,6,9,4] [] Required := by
  refine splitGap ?_ step155887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155888⟩, True.intro⟩, step155889⟩, True.intro⟩, step155890⟩, True.intro⟩, step155891⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45013 : Forces 13 101 9 [2,1,0,8,0,7,0,5,0,6,0,4] [] Required := by
  refine splitGap ?_ step92777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92778⟩, True.intro⟩, step92779⟩, True.intro⟩, step92780⟩, True.intro⟩, step92781⟩, True.intro⟩, step92782⟩, True.intro⟩
  decide +kernel

theorem step92783 : Forces 13 101 10 [2,1,0,0,8,7,0,5,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step92784 : Forces 13 101 10 [2,1,9,0,8,7,0,5,0,6,0,4] [] Required := by
  refine priced 10000 [(714,p 0x3262d464c4a0a92730839478c41862083102),(715,p 0x19316a2a4a504473982108),(714,p 0xb5ac39ce),(714,p 0x5ad6)] ?_
  decide +kernel

theorem step92785 : Forces 13 101 10 [2,1,0,9,8,7,0,5,0,6,0,4] [] Required := by
  refine priced 13 [(1,p 0x3262d464c4a0a94730939441c834618830c2)] ?_
  decide +kernel

theorem step92786 : Forces 13 101 10 [2,1,0,0,8,7,9,5,0,6,0,4] [] Required := by
  refine priced 10000 [(476,p 0x3262d464c4a05a4e292612929134618830c2),(476,p 0x64c5a8a92940d1c318818c2),(953,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step92787 : Forces 13 101 10 [2,1,0,0,8,7,0,5,9,6,0,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step92788 : Forces 13 101 10 [2,1,0,0,8,7,0,5,0,6,9,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step45014 : Forces 13 101 9 [2,1,0,0,8,7,0,5,0,6,0,4] [] Required := by
  refine splitGap ?_ step92783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92784⟩, step92785⟩, True.intro⟩, True.intro⟩, step92786⟩, True.intro⟩, step92787⟩, True.intro⟩, step92788⟩, True.intro⟩
  decide +kernel

theorem step92789 : Forces 13 101 10 [2,1,0,0,0,7,8,5,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step92790 : Forces 13 101 10 [2,1,9,0,0,7,8,5,0,6,0,4] [] Required := by
  refine priced 10001 [(89,p 0x3262d464c4a0624e2d262a89041882083902),(415,p 0x19316a2a525025271e58841842082102),(1069,p 0xc98b51529281e58841842082102),(415,p 0xc98b51529281e2108),(475,p 0x325ad425291a2108)] ?_
  decide +kernel

theorem step92791 : Forces 13 101 10 [2,1,0,9,0,7,8,5,0,6,0,4] [] Required := by
  refine priced 5000 [(201,p 0x3262d464c4a05a4e292622414834618830c2),(29,p 0x3262d464c4a05a4e292622314824418820c2),(402,p 0x19316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step92792 : Forces 13 101 10 [2,1,0,0,9,7,8,5,0,6,0,4] [] Required := by
  refine priced 10000 [(476,p 0x3262d464c4a05a4e292612929134618830c2),(476,p 0x64c5a8a92940d1c318818c2),(953,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step92793 : Forces 13 101 10 [2,1,0,0,0,7,8,5,9,6,0,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step92794 : Forces 13 101 10 [2,1,0,0,0,7,8,5,0,6,9,4] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step45015 : Forces 13 101 9 [2,1,0,0,0,7,8,5,0,6,0,4] [] Required := by
  refine splitGap ?_ step92789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92790⟩, step92791⟩, step92792⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92793⟩, True.intro⟩, step92794⟩, True.intro⟩
  decide +kernel

theorem step45016 : Forces 13 101 9 [2,1,0,0,0,7,0,5,8,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step92795 : Forces 13 101 10 [2,1,0,0,0,7,0,5,0,6,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step92796 : Forces 13 101 10 [2,1,9,0,0,7,0,5,0,6,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step155892 : Forces 13 101 11 [2,1,0,9,0,7,0,5,0,6,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step155893 : Forces 13 101 11 [2,1,10,9,0,7,0,5,0,6,8,4] [] Required := by
  refine priced 10003 [(556,p 0xc96941320e61e3148),(1111,p 0xb94941120e61a3148),(2222,p 0x739c294a)] ?_
  decide +kernel

theorem step237668 : Forces 13 101 12 [2,1,0,9,10,7,0,5,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step237669 : Forces 13 101 12 [2,1,11,9,10,7,0,5,0,6,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step237670 : Forces 13 101 12 [2,1,0,9,10,7,11,5,0,6,8,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step237671 : Forces 13 101 12 [2,1,0,9,10,7,0,5,11,6,8,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step155894 : Forces 13 101 11 [2,1,0,9,10,7,0,5,0,6,8,4] [] Required := by
  refine splitGap ?_ step237668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237669⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237670⟩, True.intro⟩, step237671⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237672 : Forces 13 101 12 [2,1,0,9,0,7,10,5,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step237673 : Forces 13 101 12 [2,1,11,9,0,7,10,5,0,6,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step237674 : Forces 13 101 12 [2,1,0,9,11,7,10,5,0,6,8,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step237675 : Forces 13 101 12 [2,1,0,9,0,7,10,5,11,6,8,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step155895 : Forces 13 101 11 [2,1,0,9,0,7,10,5,0,6,8,4] [] Required := by
  refine splitGap ?_ step237672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237673⟩, True.intro⟩, step237674⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237675⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155896 : Forces 13 101 11 [2,1,0,9,0,7,0,5,10,6,8,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step92797 : Forces 13 101 10 [2,1,0,9,0,7,0,5,0,6,8,4] [] Required := by
  refine splitGap ?_ step155892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155893⟩, True.intro⟩, step155894⟩, True.intro⟩, step155895⟩, True.intro⟩, step155896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155897 : Forces 13 101 11 [2,1,0,0,9,7,0,5,0,6,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step155898 : Forces 13 101 11 [2,1,10,0,9,7,0,5,0,6,8,4] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step237676 : Forces 13 101 12 [2,1,0,10,9,7,0,5,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step237677 : Forces 13 101 12 [2,1,11,10,9,7,0,5,0,6,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step237678 : Forces 13 101 12 [2,1,0,10,9,7,11,5,0,6,8,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step237679 : Forces 13 101 12 [2,1,0,10,9,7,0,5,11,6,8,4] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step155899 : Forces 13 101 11 [2,1,0,10,9,7,0,5,0,6,8,4] [] Required := by
  refine splitGap ?_ step237676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237677⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237678⟩, True.intro⟩, step237679⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237680 : Forces 13 101 12 [2,1,0,0,9,7,10,5,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step237681 : Forces 13 101 12 [2,1,11,0,9,7,10,5,0,6,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step395901 : Forces 13 101 14 [2,1,0,11,9,7,10,5,0,6,8,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step395902 : Forces 13 101 14 [2,1,13,11,9,7,10,5,0,6,8,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step395903 : Forces 13 101 14 [2,1,0,11,9,7,10,5,13,6,8,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step333097 : Forces 13 101 13 [2,1,0,11,9,7,10,5,0,6,8,4] [] Required := by
  refine splitGap ?_ step395901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237682 : Forces 13 101 12 [2,1,0,11,9,7,10,5,0,6,8,4] [] Required := by
  refine advance 10 12 ?_ step333097
  decide +kernel

theorem step237683 : Forces 13 101 12 [2,1,0,0,9,7,10,5,11,6,8,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step155900 : Forces 13 101 11 [2,1,0,0,9,7,10,5,0,6,8,4] [] Required := by
  refine splitGap ?_ step237680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237681⟩, step237682⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155901 : Forces 13 101 11 [2,1,0,0,9,7,0,5,10,6,8,4] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step92798 : Forces 13 101 10 [2,1,0,0,9,7,0,5,0,6,8,4] [] Required := by
  refine splitGap ?_ step155897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155898⟩, step155899⟩, True.intro⟩, True.intro⟩, step155900⟩, True.intro⟩, step155901⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92799 : Forces 13 101 10 [2,1,0,0,0,7,9,5,0,6,8,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step92800 : Forces 13 101 10 [2,1,0,0,0,7,0,5,9,6,8,4] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step45017 : Forces 13 101 9 [2,1,0,0,0,7,0,5,0,6,8,4] [] Required := by
  refine splitGap ?_ step92795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92796⟩, step92797⟩, step92798⟩, True.intro⟩, step92799⟩, True.intro⟩, step92800⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19940 : Forces 13 101 8 [2,1,0,0,0,7,0,5,0,6,0,4] [] Required := by
  refine splitGap ?_ step45011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45012⟩, step45013⟩, step45014⟩, True.intro⟩, step45015⟩, True.intro⟩, step45016⟩, True.intro⟩, step45017⟩, True.intro⟩
  decide +kernel

theorem step45018 : Forces 13 101 9 [2,1,0,0,0,0,7,5,0,6,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step45019 : Forces 13 101 9 [2,1,8,0,0,0,7,5,0,6,0,4] [] Required := by
  refine priced 10000 [(328,p 0x64c5a8b94940a49c89e68a41852082902),(164,p 0x64c5a8b94940a49c89e58a41852082902),(492,p 0x64c5a8b94940a49c89e58841842082102),(491,p 0x64c5a8b94940949c89e58841842082102),(164,p 0xc98b5094a479658841842082102),(1968,p 0x2d6b1a294a)] ?_
  decide +kernel

theorem step92801 : Forces 13 101 10 [2,1,0,8,0,0,7,5,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step92802 : Forces 13 101 10 [2,1,9,8,0,0,7,5,0,6,0,4] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step92803 : Forces 13 101 10 [2,1,0,8,9,0,7,5,0,6,0,4] [] Required := by
  refine priced 10001 [(333,p 0x3262d464c4a05a4e4c8314418834618830c2),(334,p 0x3262d464c4a0524e4c831439882c518828c2),(333,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step92804 : Forces 13 101 10 [2,1,0,8,0,9,7,5,0,6,0,4] [] Required := by
  refine priced 5000 [(201,p 0x3262d464c4a05a4e292622414834618830c2),(29,p 0x3262d464c4a05a4e292622314824418820c2),(402,p 0x19316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step92805 : Forces 13 101 10 [2,1,0,8,0,0,7,5,9,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step155902 : Forces 13 101 11 [2,1,0,8,0,0,7,5,0,6,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step155903 : Forces 13 101 11 [2,1,10,8,0,0,7,5,0,6,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step155904 : Forces 13 101 11 [2,1,0,8,10,0,7,5,0,6,9,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step237684 : Forces 13 101 12 [2,1,0,8,0,10,7,5,0,6,9,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step237685 : Forces 13 101 12 [2,1,11,8,0,10,7,5,0,6,9,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step237686 : Forces 13 101 12 [2,1,0,8,11,10,7,5,0,6,9,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step237687 : Forces 13 101 12 [2,1,0,8,0,10,7,5,11,6,9,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step155905 : Forces 13 101 11 [2,1,0,8,0,10,7,5,0,6,9,4] [] Required := by
  refine splitGap ?_ step237684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237685⟩, True.intro⟩, step237686⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237687⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155906 : Forces 13 101 11 [2,1,0,8,0,0,7,5,10,6,9,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step92806 : Forces 13 101 10 [2,1,0,8,0,0,7,5,0,6,9,4] [] Required := by
  refine splitGap ?_ step155902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155903⟩, True.intro⟩, step155904⟩, step155905⟩, True.intro⟩, True.intro⟩, step155906⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45020 : Forces 13 101 9 [2,1,0,8,0,0,7,5,0,6,0,4] [] Required := by
  refine splitGap ?_ step92801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92802⟩, True.intro⟩, step92803⟩, step92804⟩, True.intro⟩, True.intro⟩, step92805⟩, True.intro⟩, step92806⟩, True.intro⟩
  decide +kernel

theorem step92807 : Forces 13 101 10 [2,1,0,0,8,0,7,5,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step92808 : Forces 13 101 10 [2,1,9,0,8,0,7,5,0,6,0,4] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step92809 : Forces 13 101 10 [2,1,0,9,8,0,7,5,0,6,0,4] [] Required := by
  refine priced 10001 [(333,p 0x3262d464c4a05a4e4c8314418834618830c2),(334,p 0x3262d464c4a0524e4c831439882c518828c2),(333,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step92810 : Forces 13 101 10 [2,1,0,0,8,9,7,5,0,6,0,4] [] Required := by
  refine priced 10000 [(476,p 0x3262d464c4a05a4e292612929134618830c2),(476,p 0x64c5a8a92940d1c318818c2),(953,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step92811 : Forces 13 101 10 [2,1,0,0,8,0,7,5,9,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step155907 : Forces 13 101 11 [2,1,0,0,8,0,7,5,0,6,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step155908 : Forces 13 101 11 [2,1,10,0,8,0,7,5,0,6,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step155909 : Forces 13 101 11 [2,1,0,10,8,0,7,5,0,6,9,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step237688 : Forces 13 101 12 [2,1,0,0,8,10,7,5,0,6,9,4] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step237689 : Forces 13 101 12 [2,1,11,0,8,10,7,5,0,6,9,4] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step237690 : Forces 13 101 12 [2,1,0,11,8,10,7,5,0,6,9,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step237691 : Forces 13 101 12 [2,1,0,0,8,10,7,5,11,6,9,4] [] Required := by
  refine collision 4 8 8 12 30 ?_
  decide +kernel

theorem step155910 : Forces 13 101 11 [2,1,0,0,8,10,7,5,0,6,9,4] [] Required := by
  refine splitGap ?_ step237688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237689⟩, step237690⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237691⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155911 : Forces 13 101 11 [2,1,0,0,8,0,7,5,10,6,9,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step92812 : Forces 13 101 10 [2,1,0,0,8,0,7,5,0,6,9,4] [] Required := by
  refine splitGap ?_ step155907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155908⟩, step155909⟩, True.intro⟩, step155910⟩, True.intro⟩, True.intro⟩, step155911⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45021 : Forces 13 101 9 [2,1,0,0,8,0,7,5,0,6,0,4] [] Required := by
  refine splitGap ?_ step92807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92808⟩, step92809⟩, True.intro⟩, step92810⟩, True.intro⟩, True.intro⟩, step92811⟩, True.intro⟩, step92812⟩, True.intro⟩
  decide +kernel

theorem step92813 : Forces 13 101 10 [2,1,0,0,0,8,7,5,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step92814 : Forces 13 101 10 [2,1,9,0,0,8,7,5,0,6,0,4] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step92815 : Forces 13 101 10 [2,1,0,9,0,8,7,5,0,6,0,4] [] Required := by
  refine priced 5000 [(201,p 0x3262d464c4a05a4e292622414834618830c2),(29,p 0x3262d464c4a05a4e292622314824418820c2),(402,p 0x19316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step92816 : Forces 13 101 10 [2,1,0,0,9,8,7,5,0,6,0,4] [] Required := by
  refine priced 10000 [(476,p 0x3262d464c4a05a4e292612929134618830c2),(476,p 0x64c5a8a92940d1c318818c2),(953,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step92817 : Forces 13 101 10 [2,1,0,0,0,8,7,5,9,6,0,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step92818 : Forces 13 101 10 [2,1,0,0,0,8,7,5,0,6,9,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step45022 : Forces 13 101 9 [2,1,0,0,0,8,7,5,0,6,0,4] [] Required := by
  refine splitGap ?_ step92813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92814⟩, step92815⟩, step92816⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92817⟩, True.intro⟩, step92818⟩, True.intro⟩
  decide +kernel

theorem step45023 : Forces 13 101 9 [2,1,0,0,0,0,7,5,8,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step45024 : Forces 13 101 9 [2,1,0,0,0,0,7,5,0,6,8,4] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step19941 : Forces 13 101 8 [2,1,0,0,0,0,7,5,0,6,0,4] [] Required := by
  refine splitGap ?_ step45018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45019⟩, step45020⟩, step45021⟩, step45022⟩, True.intro⟩, True.intro⟩, step45023⟩, True.intro⟩, step45024⟩, True.intro⟩
  decide +kernel

theorem step19942 : Forces 13 101 8 [2,1,0,0,0,0,0,5,7,6,0,4] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d344f2c518828c2),(1,p 0x64c5a862d24d13cd24418820c2),(1,p 0x3262d444f34b1c318818c2)] ?_
  decide +kernel

theorem step45025 : Forces 13 101 9 [2,1,0,0,0,0,0,5,0,6,7,4] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step45026 : Forces 13 101 9 [2,1,8,0,0,0,0,5,0,6,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step92819 : Forces 13 101 10 [2,1,0,8,0,0,0,5,0,6,7,4] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step92820 : Forces 13 101 10 [2,1,9,8,0,0,0,5,0,6,7,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step92821 : Forces 13 101 10 [2,1,0,8,9,0,0,5,0,6,7,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step155912 : Forces 13 101 11 [2,1,0,8,0,9,0,5,0,6,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step155913 : Forces 13 101 11 [2,1,10,8,0,9,0,5,0,6,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step333098 : Forces 13 101 13 [2,1,0,8,10,9,0,5,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step333099 : Forces 13 101 13 [2,1,12,8,10,9,0,5,0,6,7,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step333100 : Forces 13 101 13 [2,1,0,8,10,9,12,5,0,6,7,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step333101 : Forces 13 101 13 [2,1,0,8,10,9,0,5,12,6,7,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step237692 : Forces 13 101 12 [2,1,0,8,10,9,0,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step333098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333099⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333100⟩, True.intro⟩, step333101⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155914 : Forces 13 101 11 [2,1,0,8,10,9,0,5,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step237692
  decide +kernel

theorem step333102 : Forces 13 101 13 [2,1,0,8,0,9,10,5,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step333103 : Forces 13 101 13 [2,1,12,8,0,9,10,5,0,6,7,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429053 : Forces 13 101 15 [2,1,0,8,12,9,10,5,0,6,7,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429054 : Forces 13 101 15 [2,1,14,8,12,9,10,5,0,6,7,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step429055 : Forces 13 101 15 [2,1,0,8,12,9,10,5,14,6,7,4] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step395904 : Forces 13 101 14 [2,1,0,8,12,9,10,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step429053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429055⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333104 : Forces 13 101 13 [2,1,0,8,12,9,10,5,0,6,7,4] [] Required := by
  refine advance 9 11 ?_ step395904
  decide +kernel

theorem step333105 : Forces 13 101 13 [2,1,0,8,0,9,10,5,12,6,7,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step237693 : Forces 13 101 12 [2,1,0,8,0,9,10,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step333102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333103⟩, True.intro⟩, step333104⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333105⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155915 : Forces 13 101 11 [2,1,0,8,0,9,10,5,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step237693
  decide +kernel

theorem step155916 : Forces 13 101 11 [2,1,0,8,0,9,0,5,10,6,7,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step92822 : Forces 13 101 10 [2,1,0,8,0,9,0,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step155912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155913⟩, True.intro⟩, step155914⟩, True.intro⟩, step155915⟩, True.intro⟩, step155916⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155917 : Forces 13 101 11 [2,1,0,8,0,0,9,5,0,6,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step155918 : Forces 13 101 11 [2,1,10,8,0,0,9,5,0,6,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step333106 : Forces 13 101 13 [2,1,0,8,10,0,9,5,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step333107 : Forces 13 101 13 [2,1,12,8,10,0,9,5,0,6,7,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step443255 : Forces 13 101 16 [2,1,0,8,10,12,9,5,0,6,7,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443256 : Forces 13 101 16 [2,1,15,8,10,12,9,5,0,6,7,4] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step443257 : Forces 13 101 16 [2,1,0,8,10,12,9,5,15,6,7,4] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step429056 : Forces 13 101 15 [2,1,0,8,10,12,9,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step443255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395905 : Forces 13 101 14 [2,1,0,8,10,12,9,5,0,6,7,4] [] Required := by
  refine advance 6 8 ?_ step429056
  decide +kernel

theorem step333108 : Forces 13 101 13 [2,1,0,8,10,12,9,5,0,6,7,4] [] Required := by
  refine advance 9 11 ?_ step395905
  decide +kernel

theorem step333109 : Forces 13 101 13 [2,1,0,8,10,0,9,5,12,6,7,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step237694 : Forces 13 101 12 [2,1,0,8,10,0,9,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step333106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333107⟩, True.intro⟩, True.intro⟩, step333108⟩, True.intro⟩, True.intro⟩, step333109⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155919 : Forces 13 101 11 [2,1,0,8,10,0,9,5,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step237694
  decide +kernel

theorem step333110 : Forces 13 101 13 [2,1,0,8,0,10,9,5,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step333111 : Forces 13 101 13 [2,1,12,8,0,10,9,5,0,6,7,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step443258 : Forces 13 101 16 [2,1,0,8,12,10,9,5,0,6,7,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443259 : Forces 13 101 16 [2,1,15,8,12,10,9,5,0,6,7,4] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step443260 : Forces 13 101 16 [2,1,0,8,12,10,9,5,15,6,7,4] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step429057 : Forces 13 101 15 [2,1,0,8,12,10,9,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step443258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443260⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395906 : Forces 13 101 14 [2,1,0,8,12,10,9,5,0,6,7,4] [] Required := by
  refine advance 6 8 ?_ step429057
  decide +kernel

theorem step333112 : Forces 13 101 13 [2,1,0,8,12,10,9,5,0,6,7,4] [] Required := by
  refine advance 9 11 ?_ step395906
  decide +kernel

theorem step333113 : Forces 13 101 13 [2,1,0,8,0,10,9,5,12,6,7,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step237695 : Forces 13 101 12 [2,1,0,8,0,10,9,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step333110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333111⟩, True.intro⟩, step333112⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155920 : Forces 13 101 11 [2,1,0,8,0,10,9,5,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step237695
  decide +kernel

theorem step155921 : Forces 13 101 11 [2,1,0,8,0,0,9,5,10,6,7,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step92823 : Forces 13 101 10 [2,1,0,8,0,0,9,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step155917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155918⟩, True.intro⟩, step155919⟩, step155920⟩, True.intro⟩, True.intro⟩, step155921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92824 : Forces 13 101 10 [2,1,0,8,0,0,0,5,9,6,7,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step45027 : Forces 13 101 9 [2,1,0,8,0,0,0,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step92819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92820⟩, True.intro⟩, step92821⟩, step92822⟩, step92823⟩, True.intro⟩, step92824⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92825 : Forces 13 101 10 [2,1,0,0,8,0,0,5,0,6,7,4] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step92826 : Forces 13 101 10 [2,1,9,0,8,0,0,5,0,6,7,4] [] Required := by
  refine priced 10003 [(667,p 0xc98941344731468a41852082902),(2000,p 0x99294113c63142908)] ?_
  decide +kernel

theorem step92827 : Forces 13 101 10 [2,1,0,9,8,0,0,5,0,6,7,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step92828 : Forces 13 101 10 [2,1,0,0,8,9,0,5,0,6,7,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step155922 : Forces 13 101 11 [2,1,0,0,8,0,9,5,0,6,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step155923 : Forces 13 101 11 [2,1,10,0,8,0,9,5,0,6,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step333114 : Forces 13 101 13 [2,1,0,10,8,0,9,5,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step333115 : Forces 13 101 13 [2,1,12,10,8,0,9,5,0,6,7,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step443261 : Forces 13 101 16 [2,1,0,10,8,12,9,5,0,6,7,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443262 : Forces 13 101 16 [2,1,15,10,8,12,9,5,0,6,7,4] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step443263 : Forces 13 101 16 [2,1,0,10,8,12,9,5,15,6,7,4] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step429058 : Forces 13 101 15 [2,1,0,10,8,12,9,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step443261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443263⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395907 : Forces 13 101 14 [2,1,0,10,8,12,9,5,0,6,7,4] [] Required := by
  refine advance 6 8 ?_ step429058
  decide +kernel

theorem step333116 : Forces 13 101 13 [2,1,0,10,8,12,9,5,0,6,7,4] [] Required := by
  refine advance 9 11 ?_ step395907
  decide +kernel

theorem step333117 : Forces 13 101 13 [2,1,0,10,8,0,9,5,12,6,7,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step237696 : Forces 13 101 12 [2,1,0,10,8,0,9,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step333114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333115⟩, True.intro⟩, True.intro⟩, step333116⟩, True.intro⟩, True.intro⟩, step333117⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155924 : Forces 13 101 11 [2,1,0,10,8,0,9,5,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step237696
  decide +kernel

theorem step333118 : Forces 13 101 13 [2,1,0,0,8,10,9,5,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step333119 : Forces 13 101 13 [2,1,12,0,8,10,9,5,0,6,7,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step443264 : Forces 13 101 16 [2,1,0,12,8,10,9,5,0,6,7,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443265 : Forces 13 101 16 [2,1,15,12,8,10,9,5,0,6,7,4] [] Required := by
  refine collision 2 4 4 7 27 ?_
  decide +kernel

theorem step443266 : Forces 13 101 16 [2,1,0,12,8,10,9,5,15,6,7,4] [] Required := by
  refine collision 4 8 8 12 32 ?_
  decide +kernel

theorem step429059 : Forces 13 101 15 [2,1,0,12,8,10,9,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step443264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443266⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395908 : Forces 13 101 14 [2,1,0,12,8,10,9,5,0,6,7,4] [] Required := by
  refine advance 6 8 ?_ step429059
  decide +kernel

theorem step333120 : Forces 13 101 13 [2,1,0,12,8,10,9,5,0,6,7,4] [] Required := by
  refine advance 9 11 ?_ step395908
  decide +kernel

theorem step333121 : Forces 13 101 13 [2,1,0,0,8,10,9,5,12,6,7,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step237697 : Forces 13 101 12 [2,1,0,0,8,10,9,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step333118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333119⟩, step333120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333121⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155925 : Forces 13 101 11 [2,1,0,0,8,10,9,5,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step237697
  decide +kernel

theorem step155926 : Forces 13 101 11 [2,1,0,0,8,0,9,5,10,6,7,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step92829 : Forces 13 101 10 [2,1,0,0,8,0,9,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step155922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155923⟩, step155924⟩, True.intro⟩, step155925⟩, True.intro⟩, True.intro⟩, step155926⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92830 : Forces 13 101 10 [2,1,0,0,8,0,0,5,9,6,7,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step45028 : Forces 13 101 9 [2,1,0,0,8,0,0,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step92825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92826⟩, step92827⟩, True.intro⟩, step92828⟩, step92829⟩, True.intro⟩, step92830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92831 : Forces 13 101 10 [2,1,0,0,0,8,0,5,0,6,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step92832 : Forces 13 101 10 [2,1,9,0,0,8,0,5,0,6,7,4] [] Required := by
  refine priced 5 [(1,p 0x54a4a0890730d2c420c2104),(1,p 0x4a521ce71a2108)] ?_
  decide +kernel

theorem step155927 : Forces 13 101 11 [2,1,0,9,0,8,0,5,0,6,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step155928 : Forces 13 101 11 [2,1,10,9,0,8,0,5,0,6,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step333122 : Forces 13 101 13 [2,1,0,9,10,8,0,5,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step333123 : Forces 13 101 13 [2,1,12,9,10,8,0,5,0,6,7,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step333124 : Forces 13 101 13 [2,1,0,9,10,8,12,5,0,6,7,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step333125 : Forces 13 101 13 [2,1,0,9,10,8,0,5,12,6,7,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step237698 : Forces 13 101 12 [2,1,0,9,10,8,0,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step333122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333123⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333124⟩, True.intro⟩, step333125⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155929 : Forces 13 101 11 [2,1,0,9,10,8,0,5,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step237698
  decide +kernel

theorem step333126 : Forces 13 101 13 [2,1,0,9,0,8,10,5,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step333127 : Forces 13 101 13 [2,1,12,9,0,8,10,5,0,6,7,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429060 : Forces 13 101 15 [2,1,0,9,12,8,10,5,0,6,7,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429061 : Forces 13 101 15 [2,1,14,9,12,8,10,5,0,6,7,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step429062 : Forces 13 101 15 [2,1,0,9,12,8,10,5,14,6,7,4] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step395909 : Forces 13 101 14 [2,1,0,9,12,8,10,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step429060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429062⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333128 : Forces 13 101 13 [2,1,0,9,12,8,10,5,0,6,7,4] [] Required := by
  refine advance 9 11 ?_ step395909
  decide +kernel

theorem step333129 : Forces 13 101 13 [2,1,0,9,0,8,10,5,12,6,7,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step237699 : Forces 13 101 12 [2,1,0,9,0,8,10,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step333126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333127⟩, True.intro⟩, step333128⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155930 : Forces 13 101 11 [2,1,0,9,0,8,10,5,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step237699
  decide +kernel

theorem step155931 : Forces 13 101 11 [2,1,0,9,0,8,0,5,10,6,7,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step92833 : Forces 13 101 10 [2,1,0,9,0,8,0,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step155927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155928⟩, True.intro⟩, step155929⟩, True.intro⟩, step155930⟩, True.intro⟩, step155931⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92834 : Forces 13 101 10 [2,1,0,0,9,8,0,5,0,6,7,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step92835 : Forces 13 101 10 [2,1,0,0,0,8,9,5,0,6,7,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step92836 : Forces 13 101 10 [2,1,0,0,0,8,0,5,9,6,7,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step45029 : Forces 13 101 9 [2,1,0,0,0,8,0,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step92831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92832⟩, step92833⟩, step92834⟩, True.intro⟩, step92835⟩, True.intro⟩, step92836⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45030 : Forces 13 101 9 [2,1,0,0,0,0,8,5,0,6,7,4] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step45031 : Forces 13 101 9 [2,1,0,0,0,0,0,5,8,6,7,4] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step19943 : Forces 13 101 8 [2,1,0,0,0,0,0,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step45025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45026⟩, step45027⟩, step45028⟩, step45029⟩, step45030⟩, True.intro⟩, step45031⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19944 : Forces 13 101 8 [2,1,0,0,0,0,0,5,0,0,6,4] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d344f2c518828c2),(1,p 0xcb24a504d13cd24418820c2),(1,p 0xca64a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step19945 : Forces 13 101 8 [2,1,7,0,0,0,0,5,0,0,6,4] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

end Pure13L101
