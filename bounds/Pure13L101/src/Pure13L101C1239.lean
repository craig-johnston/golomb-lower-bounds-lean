import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37234 : Forces 13 101 9 [1,0,0,0,6,3,0,4,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc20e51e5962882),(1,p 0x65925282641cc1ce51a4922082),(1,p 0x3299294111ce61638e1882)] ?_
  decide +kernel

theorem step37235 : Forces 13 101 9 [1,8,0,0,6,3,0,4,0,0,5,2] [] Required := by
  refine collision 0 2 4 6 9 ?_
  decide +kernel

theorem step138833 : Forces 13 101 11 [1,0,8,0,6,3,0,4,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step308749 : Forces 13 101 13 [1,10,8,0,6,3,0,4,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step308750 : Forces 13 101 13 [1,10,8,12,6,3,0,4,0,0,5,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step308751 : Forces 13 101 13 [1,10,8,0,6,3,12,4,0,0,5,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step308752 : Forces 13 101 13 [1,10,8,0,6,3,0,4,12,0,5,2] [] Required := by
  refine priced 9999 [(222,p 0xc98a48c520992730939478c41862083102),(667,p 0xc98a48c520992730939468c41842082102),(222,p 0xc98a48c520992730839468c41842082102)] ?_
  decide +kernel

theorem step308753 : Forces 13 101 13 [1,10,8,0,6,3,0,4,0,12,5,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step215944 : Forces 13 101 12 [1,10,8,0,6,3,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step308749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step308750⟩, True.intro⟩, True.intro⟩, step308751⟩, True.intro⟩, step308752⟩, step308753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138834 : Forces 13 101 11 [1,10,8,0,6,3,0,4,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step215944
  decide +kernel

theorem step138835 : Forces 13 101 11 [1,0,8,10,6,3,0,4,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step138836 : Forces 13 101 11 [1,0,8,0,6,3,10,4,0,0,5,2] [] Required := by
  refine priced 10000 [(147,p 0x1964c4a0524e25261292911c831a3082),(735,p 0x659252812938d14830e1882),(1030,p 0x32a92940d10830e1882),(735,p 0x25290a1082)] ?_
  decide +kernel

theorem step138837 : Forces 13 101 11 [1,0,8,0,6,3,0,4,10,0,5,2] [] Required := by
  refine priced 9997 [(714,p 0x19314918a41324e612728f1883162882),(357,p 0x19314918a41324e610728d18830e1882),(358,p 0x294a0a1082)] ?_
  decide +kernel

theorem step215945 : Forces 13 101 12 [1,0,8,0,6,3,0,4,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step380801 : Forces 13 101 14 [1,11,8,0,6,3,0,4,0,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step380802 : Forces 13 101 14 [1,11,8,13,6,3,0,4,0,10,5,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step380803 : Forces 13 101 14 [1,11,8,0,6,3,13,4,0,10,5,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step380804 : Forces 13 101 14 [1,11,8,0,6,3,0,4,13,10,5,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step308754 : Forces 13 101 13 [1,11,8,0,6,3,0,4,0,10,5,2] [] Required := by
  refine splitGap ?_ step380801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380802⟩, True.intro⟩, True.intro⟩, step380803⟩, True.intro⟩, step380804⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215946 : Forces 13 101 12 [1,11,8,0,6,3,0,4,0,10,5,2] [] Required := by
  refine advance 0 2 ?_ step308754
  decide +kernel

theorem step215947 : Forces 13 101 12 [1,0,8,11,6,3,0,4,0,10,5,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step215948 : Forces 13 101 12 [1,0,8,0,6,3,11,4,0,10,5,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step215949 : Forces 13 101 12 [1,0,8,0,6,3,0,4,11,10,5,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step138838 : Forces 13 101 11 [1,0,8,0,6,3,0,4,0,10,5,2] [] Required := by
  refine splitGap ?_ step215945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step215946⟩, True.intro⟩, step215947⟩, True.intro⟩, True.intro⟩, step215948⟩, True.intro⟩, step215949⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78511 : Forces 13 101 10 [1,0,8,0,6,3,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step138833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step138834⟩, True.intro⟩, step138835⟩, True.intro⟩, True.intro⟩, step138836⟩, True.intro⟩, step138837⟩, step138838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37236 : Forces 13 101 9 [1,0,8,0,6,3,0,4,0,0,5,2] [] Required := by
  refine advance 4 6 ?_ step78511
  decide +kernel

theorem step37237 : Forces 13 101 9 [1,0,0,8,6,3,0,4,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x32c98941324e61072883906962882)] ?_
  decide +kernel

theorem step37238 : Forces 13 101 9 [1,0,0,0,6,3,8,4,0,0,5,2] [] Required := by
  refine priced 100 [(3,p 0x32c98940c49c624c31252a9a24082),(1,p 0xca64a5025271a38e1882),(13,p 0x65325281638e1882),(1,p 0x55325281638a1082)] ?_
  decide +kernel

theorem step37239 : Forces 13 101 9 [1,0,0,0,6,3,0,4,8,0,5,2] [] Required := by
  refine priced 10001 [(38,p 0x32629231482a49cc24e5226962882),(840,p 0x32629231482649cc24e51a6962882),(229,p 0x32629231482649cc20e51a58e1882),(76,p 0x839c38a1082)] ?_
  decide +kernel

theorem step138839 : Forces 13 101 11 [1,0,0,0,6,3,0,4,0,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc20e51e5962882),(1,p 0x1925282641cc1ce51a4922082),(1,p 0x99294111ce61638e1882)] ?_
  decide +kernel

theorem step308755 : Forces 13 101 13 [1,10,0,0,6,3,0,4,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step420327 : Forces 13 101 15 [1,10,12,0,6,3,0,4,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step420328 : Forces 13 101 15 [1,10,12,14,6,3,0,4,0,8,5,2] [] Required := by
  refine collision 0 3 3 6 23 ?_
  decide +kernel

theorem step420329 : Forces 13 101 15 [1,10,12,0,6,3,14,4,0,8,5,2] [] Required := by
  refine collision 0 3 4 7 23 ?_
  decide +kernel

theorem step420330 : Forces 13 101 15 [1,10,12,0,6,3,0,4,14,8,5,2] [] Required := by
  refine collision 1 3 8 10 22 ?_
  decide +kernel

theorem step380805 : Forces 13 101 14 [1,10,12,0,6,3,0,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step420327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420328⟩, True.intro⟩, True.intro⟩, step420329⟩, True.intro⟩, step420330⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308756 : Forces 13 101 13 [1,10,12,0,6,3,0,4,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step380805
  decide +kernel

theorem step420331 : Forces 13 101 15 [1,10,0,12,6,3,0,4,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step447177 : Forces 13 101 17 [1,10,14,12,6,3,0,4,0,8,5,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step447178 : Forces 13 101 17 [1,10,14,12,6,3,16,4,0,8,5,2] [] Required := by
  refine collision 0 3 4 7 25 ?_
  decide +kernel

theorem step447179 : Forces 13 101 17 [1,10,14,12,6,3,0,4,16,8,5,2] [] Required := by
  refine collision 1 3 8 10 24 ?_
  decide +kernel

theorem step439393 : Forces 13 101 16 [1,10,14,12,6,3,0,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step447177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447178⟩, True.intro⟩, step447179⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420332 : Forces 13 101 15 [1,10,14,12,6,3,0,4,0,8,5,2] [] Required := by
  refine advance 9 12 ?_ step439393
  decide +kernel

theorem step420333 : Forces 13 101 15 [1,10,0,12,6,3,14,4,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step420334 : Forces 13 101 15 [1,10,0,12,6,3,0,4,14,8,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step380806 : Forces 13 101 14 [1,10,0,12,6,3,0,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step420331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420332⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420333⟩, True.intro⟩, step420334⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308757 : Forces 13 101 13 [1,10,0,12,6,3,0,4,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step380806
  decide +kernel

theorem step308758 : Forces 13 101 13 [1,10,0,0,6,3,12,4,0,8,5,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step308759 : Forces 13 101 13 [1,10,0,0,6,3,0,4,12,8,5,2] [] Required := by
  refine priced 10003 [(1429,p 0x1320e610728d2c318818c2),(1428,p 0x1618c6)] ?_
  decide +kernel

theorem step215950 : Forces 13 101 12 [1,10,0,0,6,3,0,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step308755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308756⟩, step308757⟩, True.intro⟩, True.intro⟩, step308758⟩, True.intro⟩, step308759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138840 : Forces 13 101 11 [1,10,0,0,6,3,0,4,0,8,5,2] [] Required := by
  refine advance 0 2 ?_ step215950
  decide +kernel

theorem step215951 : Forces 13 101 12 [1,0,10,0,6,3,0,4,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step420335 : Forces 13 101 15 [1,11,10,0,6,3,0,4,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step447180 : Forces 13 101 17 [1,11,10,14,6,3,0,4,0,8,5,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step447181 : Forces 13 101 17 [1,11,10,14,6,3,16,4,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step447182 : Forces 13 101 17 [1,11,10,14,6,3,0,4,16,8,5,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step439394 : Forces 13 101 16 [1,11,10,14,6,3,0,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step447180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447181⟩, True.intro⟩, step447182⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420336 : Forces 13 101 15 [1,11,10,14,6,3,0,4,0,8,5,2] [] Required := by
  refine advance 9 12 ?_ step439394
  decide +kernel

theorem step420337 : Forces 13 101 15 [1,11,10,0,6,3,14,4,0,8,5,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step420338 : Forces 13 101 15 [1,11,10,0,6,3,0,4,14,8,5,2] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step380807 : Forces 13 101 14 [1,11,10,0,6,3,0,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step420335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420336⟩, True.intro⟩, True.intro⟩, step420337⟩, True.intro⟩, step420338⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308760 : Forces 13 101 13 [1,11,10,0,6,3,0,4,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step380807
  decide +kernel

theorem step215952 : Forces 13 101 12 [1,11,10,0,6,3,0,4,0,8,5,2] [] Required := by
  refine advance 0 2 ?_ step308760
  decide +kernel

theorem step215953 : Forces 13 101 12 [1,0,10,11,6,3,0,4,0,8,5,2] [] Required := by
  refine priced 10001 [(335,p 0x3262504c939841ca20e41a3082),(439,p 0x1931282649cc20e5122082),(105,p 0x1931282241cc20e5122082),(167,p 0xa92941120e6122082),(460,p 0x992941120e60e1882),(272,p 0xa1082)] ?_
  decide +kernel

theorem step215954 : Forces 13 101 12 [1,0,10,0,6,3,11,4,0,8,5,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step215955 : Forces 13 101 12 [1,0,10,0,6,3,0,4,11,8,5,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step138841 : Forces 13 101 11 [1,0,10,0,6,3,0,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step215951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step215952⟩, True.intro⟩, step215953⟩, True.intro⟩, True.intro⟩, step215954⟩, True.intro⟩, step215955⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138842 : Forces 13 101 11 [1,0,0,10,6,3,0,4,0,8,5,2] [] Required := by
  refine priced 80 [(2,p 0xc98941528e612728839079a3082),(2,p 0xc98941528e612728839069a3082),(2,p 0xc98941324e610728839069a3082),(1,p 0x64c4a0890730839468e1882)] ?_
  decide +kernel

theorem step138843 : Forces 13 101 11 [1,0,0,0,6,3,10,4,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step138844 : Forces 13 101 11 [1,0,0,0,6,3,0,4,10,8,5,2] [] Required := by
  refine priced 10003 [(1429,p 0x2641cc20e51a68e1882),(1428,p 0x38a1082)] ?_
  decide +kernel

theorem step78512 : Forces 13 101 10 [1,0,0,0,6,3,0,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step138839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step138840⟩, step138841⟩, step138842⟩, True.intro⟩, True.intro⟩, step138843⟩, True.intro⟩, step138844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37240 : Forces 13 101 9 [1,0,0,0,6,3,0,4,0,8,5,2] [] Required := by
  refine advance 4 6 ?_ step78512
  decide +kernel

theorem step16706 : Forces 13 101 8 [1,0,0,0,6,3,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step37234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37235⟩, step37236⟩, step37237⟩, True.intro⟩, True.intro⟩, step37238⟩, True.intro⟩, step37239⟩, step37240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7707 : Forces 13 101 7 [1,0,0,0,6,3,0,4,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step16706
  decide +kernel

theorem step7708 : Forces 13 101 7 [1,0,0,0,0,3,6,4,0,0,5,2] [] Required := by
  refine priced 10003 [(345,p 0x659312818938c4989a689a3082),(345,p 0x657292812938949889a4922082),(344,p 0x194c94a069648e1882),(345,p 0x194c94a069238e1882),(690,p 0x294a1238a1082)] ?_
  decide +kernel

theorem step7709 : Forces 13 101 7 [1,0,0,0,0,3,0,4,6,0,5,2] [] Required := by
  refine priced 10008 [(78,p 0x64c524629064c3989a689a3082),(969,p 0x64c52462904c939889a6922082),(116,p 0x52944c939869248e1882),(620,p 0x59238a1082),(77,p 0x1238a1082),(776,p 0xa1082)] ?_
  decide +kernel

theorem step37241 : Forces 13 101 9 [1,0,0,0,0,3,0,4,0,6,5,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504c939889e5962882),(1,p 0x324a504c839879a4922082),(1,p 0x264a5044739869638e1882)] ?_
  decide +kernel

theorem step138845 : Forces 13 101 11 [1,8,0,0,0,3,0,4,0,6,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step308761 : Forces 13 101 13 [1,8,10,0,0,3,0,4,0,6,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step420339 : Forces 13 101 15 [1,8,10,12,0,3,0,4,0,6,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step439395 : Forces 13 101 16 [1,8,10,12,14,3,0,4,0,6,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step439396 : Forces 13 101 16 [1,8,10,12,14,3,15,4,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step439397 : Forces 13 101 16 [1,8,10,12,14,3,0,4,15,6,5,2] [] Required := by
  refine collision 3 5 8 11 26 ?_
  decide +kernel

theorem step420340 : Forces 13 101 15 [1,8,10,12,14,3,0,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step439395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439396⟩, True.intro⟩, step439397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420341 : Forces 13 101 15 [1,8,10,12,0,3,14,4,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step420342 : Forces 13 101 15 [1,8,10,12,0,3,0,4,14,6,5,2] [] Required := by
  refine collision 0 4 7 12 31 ?_
  decide +kernel

theorem step380808 : Forces 13 101 14 [1,8,10,12,0,3,0,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step420339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420340⟩, True.intro⟩, step420341⟩, True.intro⟩, step420342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308762 : Forces 13 101 13 [1,8,10,12,0,3,0,4,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step380808
  decide +kernel

theorem step420343 : Forces 13 101 15 [1,8,10,0,12,3,0,4,0,6,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step447183 : Forces 13 101 17 [1,8,10,14,12,3,0,4,0,6,5,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step447184 : Forces 13 101 17 [1,8,10,14,12,3,16,4,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step447185 : Forces 13 101 17 [1,8,10,14,12,3,0,4,16,6,5,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step439398 : Forces 13 101 16 [1,8,10,14,12,3,0,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step447183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447184⟩, True.intro⟩, step447185⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420344 : Forces 13 101 15 [1,8,10,14,12,3,0,4,0,6,5,2] [] Required := by
  refine advance 4 6 ?_ step439398
  decide +kernel

theorem step420345 : Forces 13 101 15 [1,8,10,0,12,3,14,4,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step420346 : Forces 13 101 15 [1,8,10,0,12,3,0,4,14,6,5,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step380809 : Forces 13 101 14 [1,8,10,0,12,3,0,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step420343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420344⟩, True.intro⟩, True.intro⟩, step420345⟩, True.intro⟩, step420346⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308763 : Forces 13 101 13 [1,8,10,0,12,3,0,4,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step380809
  decide +kernel

theorem step308764 : Forces 13 101 13 [1,8,10,0,0,3,12,4,0,6,5,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step308765 : Forces 13 101 13 [1,8,10,0,0,3,0,4,12,6,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step215956 : Forces 13 101 12 [1,8,10,0,0,3,0,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step308761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step308762⟩, step308763⟩, True.intro⟩, step308764⟩, True.intro⟩, step308765⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138846 : Forces 13 101 11 [1,8,10,0,0,3,0,4,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step215956
  decide +kernel

theorem step308766 : Forces 13 101 13 [1,8,0,10,0,3,0,4,0,6,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step420347 : Forces 13 101 15 [1,8,12,10,0,3,0,4,0,6,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step439399 : Forces 13 101 16 [1,8,12,10,14,3,0,4,0,6,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step439400 : Forces 13 101 16 [1,8,12,10,14,3,15,4,0,6,5,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step439401 : Forces 13 101 16 [1,8,12,10,14,3,0,4,15,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step420348 : Forces 13 101 15 [1,8,12,10,14,3,0,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step439399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439400⟩, True.intro⟩, step439401⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420349 : Forces 13 101 15 [1,8,12,10,0,3,14,4,0,6,5,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step420350 : Forces 13 101 15 [1,8,12,10,0,3,0,4,14,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step380810 : Forces 13 101 14 [1,8,12,10,0,3,0,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step420347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420348⟩, True.intro⟩, step420349⟩, True.intro⟩, step420350⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308767 : Forces 13 101 13 [1,8,12,10,0,3,0,4,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step380810
  decide +kernel

theorem step420351 : Forces 13 101 15 [1,8,0,10,12,3,0,4,0,6,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step420352 : Forces 13 101 15 [1,8,14,10,12,3,0,4,0,6,5,2] [] Required := by
  refine collision 1 3 3 5 22 ?_
  decide +kernel

theorem step447186 : Forces 13 101 17 [1,8,0,10,12,3,14,4,0,6,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447187 : Forces 13 101 17 [1,8,16,10,12,3,14,4,0,6,5,2] [] Required := by
  refine collision 0 3 3 6 25 ?_
  decide +kernel

theorem step447188 : Forces 13 101 17 [1,8,0,10,12,3,14,4,16,6,5,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step439402 : Forces 13 101 16 [1,8,0,10,12,3,14,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step447186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447187⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447188⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420353 : Forces 13 101 15 [1,8,0,10,12,3,14,4,0,6,5,2] [] Required := by
  refine advance 4 6 ?_ step439402
  decide +kernel

theorem step420354 : Forces 13 101 15 [1,8,0,10,12,3,0,4,14,6,5,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step380811 : Forces 13 101 14 [1,8,0,10,12,3,0,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step420351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420352⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420353⟩, True.intro⟩, step420354⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308768 : Forces 13 101 13 [1,8,0,10,12,3,0,4,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step380811
  decide +kernel

theorem step420355 : Forces 13 101 15 [1,8,0,10,0,3,12,4,0,6,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step449995 : Forces 13 101 18 [1,8,14,10,0,3,12,4,0,6,5,2] [17] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step449996 : Forces 13 101 18 [1,8,14,10,17,3,12,4,0,6,5,2] [] Required := by
  refine collision 1 4 4 7 32 ?_
  decide +kernel

theorem step449997 : Forces 13 101 18 [1,8,14,10,0,3,12,4,17,6,5,2] [] Required := by
  refine collision 0 3 8 10 23 ?_
  decide +kernel

theorem step447189 : Forces 13 101 17 [1,8,14,10,0,3,12,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step449995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449996⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449997⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439403 : Forces 13 101 16 [1,8,14,10,0,3,12,4,0,6,5,2] [] Required := by
  refine advance 6 8 ?_ step447189
  decide +kernel

theorem step420356 : Forces 13 101 15 [1,8,14,10,0,3,12,4,0,6,5,2] [] Required := by
  refine advance 5 7 ?_ step439403
  decide +kernel

theorem step420357 : Forces 13 101 15 [1,8,0,10,14,3,12,4,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0xc98940a49c4a4c2c418820c2),(4,p 0x18c6)] ?_
  decide +kernel

theorem step420358 : Forces 13 101 15 [1,8,0,10,0,3,12,4,14,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step380812 : Forces 13 101 14 [1,8,0,10,0,3,12,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step420355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420356⟩, True.intro⟩, step420357⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420358⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308769 : Forces 13 101 13 [1,8,0,10,0,3,12,4,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step380812
  decide +kernel

theorem step308770 : Forces 13 101 13 [1,8,0,10,0,3,0,4,12,6,5,2] [] Required := by
  refine priced 9996 [(45,p 0x172ce62641483c618830c2),(128,p 0x172ce622414834618830c2),(45,p 0x1528e622394834618830c2),(21,p 0x1120e622394834418820c2),(12,p 0x1120e622314824418820c2),(907,p 0x1120e61e314824418820c2),(21,p 0x1120e61e314824318818c2),(317,p 0x1120e61e31481c318818c2),(66,p 0x448398314a1c318818c2),(140,p 0x3c7398314a1c318818c2)] ?_
  decide +kernel

theorem step215957 : Forces 13 101 12 [1,8,0,10,0,3,0,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step308766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308767⟩, True.intro⟩, step308768⟩, True.intro⟩, step308769⟩, True.intro⟩, step308770⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138847 : Forces 13 101 11 [1,8,0,10,0,3,0,4,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step215957
  decide +kernel

theorem step138848 : Forces 13 101 11 [1,8,0,0,10,3,0,4,0,6,5,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step138849 : Forces 13 101 11 [1,8,0,0,0,3,10,4,0,6,5,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step138850 : Forces 13 101 11 [1,8,0,0,0,3,0,4,10,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step78513 : Forces 13 101 10 [1,8,0,0,0,3,0,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step138845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138846⟩, step138847⟩, step138848⟩, True.intro⟩, step138849⟩, True.intro⟩, step138850⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37242 : Forces 13 101 9 [1,8,0,0,0,3,0,4,0,6,5,2] [] Required := by
  refine advance 0 2 ?_ step78513
  decide +kernel

theorem step78514 : Forces 13 101 10 [1,0,8,0,0,3,0,4,0,6,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step308771 : Forces 13 101 13 [1,9,8,0,0,3,0,4,0,6,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step420359 : Forces 13 101 15 [1,9,8,12,0,3,0,4,0,6,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step420360 : Forces 13 101 15 [1,9,8,12,14,3,0,4,0,6,5,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step420361 : Forces 13 101 15 [1,9,8,12,0,3,14,4,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step420362 : Forces 13 101 15 [1,9,8,12,0,3,0,4,14,6,5,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step380813 : Forces 13 101 14 [1,9,8,12,0,3,0,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step420359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420360⟩, True.intro⟩, step420361⟩, True.intro⟩, step420362⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308772 : Forces 13 101 13 [1,9,8,12,0,3,0,4,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step380813
  decide +kernel

theorem step420363 : Forces 13 101 15 [1,9,8,0,12,3,0,4,0,6,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step447190 : Forces 13 101 17 [1,9,8,14,12,3,0,4,0,6,5,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step447191 : Forces 13 101 17 [1,9,8,14,12,3,16,4,0,6,5,2] [] Required := by
  refine collision 1 4 4 7 31 ?_
  decide +kernel

theorem step447192 : Forces 13 101 17 [1,9,8,14,12,3,0,4,16,6,5,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step439404 : Forces 13 101 16 [1,9,8,14,12,3,0,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step447190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447191⟩, True.intro⟩, step447192⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420364 : Forces 13 101 15 [1,9,8,14,12,3,0,4,0,6,5,2] [] Required := by
  refine advance 4 6 ?_ step439404
  decide +kernel

theorem step420365 : Forces 13 101 15 [1,9,8,0,12,3,14,4,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step420366 : Forces 13 101 15 [1,9,8,0,12,3,0,4,14,6,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step380814 : Forces 13 101 14 [1,9,8,0,12,3,0,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step420363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420364⟩, True.intro⟩, True.intro⟩, step420365⟩, True.intro⟩, step420366⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308773 : Forces 13 101 13 [1,9,8,0,12,3,0,4,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step380814
  decide +kernel

theorem step308774 : Forces 13 101 13 [1,9,8,0,0,3,12,4,0,6,5,2] [] Required := by
  refine priced 5 [(1,p 0x5494a06962106),(1,p 0x1325281a2108)] ?_
  decide +kernel

theorem step308775 : Forces 13 101 13 [1,9,8,0,0,3,0,4,12,6,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step215958 : Forces 13 101 12 [1,9,8,0,0,3,0,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step308771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step308772⟩, step308773⟩, True.intro⟩, step308774⟩, True.intro⟩, step308775⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138851 : Forces 13 101 11 [1,9,8,0,0,3,0,4,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step215958
  decide +kernel

theorem step78515 : Forces 13 101 10 [1,9,8,0,0,3,0,4,0,6,5,2] [] Required := by
  refine advance 0 2 ?_ step138851
  decide +kernel

theorem step138852 : Forces 13 101 11 [1,0,8,9,0,3,0,4,0,6,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step138853 : Forces 13 101 11 [1,10,8,9,0,3,0,4,0,6,5,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step138854 : Forces 13 101 11 [1,0,8,9,10,3,0,4,0,6,5,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step138855 : Forces 13 101 11 [1,0,8,9,0,3,10,4,0,6,5,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step138856 : Forces 13 101 11 [1,0,8,9,0,3,0,4,10,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step78516 : Forces 13 101 10 [1,0,8,9,0,3,0,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step138852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step138853⟩, True.intro⟩, True.intro⟩, step138854⟩, True.intro⟩, step138855⟩, True.intro⟩, step138856⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138857 : Forces 13 101 11 [1,0,8,0,9,3,0,4,0,6,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step138858 : Forces 13 101 11 [1,10,8,0,9,3,0,4,0,6,5,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step138859 : Forces 13 101 11 [1,0,8,10,9,3,0,4,0,6,5,2] [] Required := by
  refine priced 10001 [(335,p 0x3262504c939841ca20e41a3082),(439,p 0x1931282649cc20e5122082),(105,p 0x1931282241cc20e5122082),(167,p 0xa92941120e6122082),(460,p 0x992941120e60e1882),(272,p 0xa1082)] ?_
  decide +kernel

theorem step138860 : Forces 13 101 11 [1,0,8,0,9,3,10,4,0,6,5,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step138861 : Forces 13 101 11 [1,0,8,0,9,3,0,4,10,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step78517 : Forces 13 101 10 [1,0,8,0,9,3,0,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step138857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step138858⟩, True.intro⟩, step138859⟩, True.intro⟩, True.intro⟩, step138860⟩, True.intro⟩, step138861⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78518 : Forces 13 101 10 [1,0,8,0,0,3,9,4,0,6,5,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step78519 : Forces 13 101 10 [1,0,8,0,0,3,0,4,9,6,5,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step37243 : Forces 13 101 9 [1,0,8,0,0,3,0,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step78514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78515⟩, True.intro⟩, step78516⟩, step78517⟩, True.intro⟩, step78518⟩, True.intro⟩, step78519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78520 : Forces 13 101 10 [1,0,0,8,0,3,0,4,0,6,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step308776 : Forces 13 101 13 [1,9,0,8,0,3,0,4,0,6,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step420367 : Forces 13 101 15 [1,9,12,8,0,3,0,4,0,6,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step420368 : Forces 13 101 15 [1,9,12,8,14,3,0,4,0,6,5,2] [] Required := by
  refine collision 0 3 3 5 22 ?_
  decide +kernel

theorem step420369 : Forces 13 101 15 [1,9,12,8,0,3,14,4,0,6,5,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step420370 : Forces 13 101 15 [1,9,12,8,0,3,0,4,14,6,5,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step380815 : Forces 13 101 14 [1,9,12,8,0,3,0,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step420367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420368⟩, True.intro⟩, step420369⟩, True.intro⟩, step420370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308777 : Forces 13 101 13 [1,9,12,8,0,3,0,4,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step380815
  decide +kernel

theorem step420371 : Forces 13 101 15 [1,9,0,8,12,3,0,4,0,6,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step420372 : Forces 13 101 15 [1,9,14,8,12,3,0,4,0,6,5,2] [] Required := by
  refine collision 1 3 3 6 23 ?_
  decide +kernel

theorem step447193 : Forces 13 101 17 [1,9,0,8,12,3,14,4,0,6,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447194 : Forces 13 101 17 [1,9,16,8,12,3,14,4,0,6,5,2] [] Required := by
  refine collision 1 4 4 8 33 ?_
  decide +kernel

theorem step447195 : Forces 13 101 17 [1,9,0,8,12,3,14,4,16,6,5,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step439405 : Forces 13 101 16 [1,9,0,8,12,3,14,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step447193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447195⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420373 : Forces 13 101 15 [1,9,0,8,12,3,14,4,0,6,5,2] [] Required := by
  refine advance 4 6 ?_ step439405
  decide +kernel

theorem step420374 : Forces 13 101 15 [1,9,0,8,12,3,0,4,14,6,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step380816 : Forces 13 101 14 [1,9,0,8,12,3,0,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step420371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420372⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420373⟩, True.intro⟩, step420374⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308778 : Forces 13 101 13 [1,9,0,8,12,3,0,4,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step380816
  decide +kernel

theorem step420375 : Forces 13 101 15 [1,9,0,8,0,3,12,4,0,6,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step449998 : Forces 13 101 18 [1,9,14,8,0,3,12,4,0,6,5,2] [17] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step449999 : Forces 13 101 18 [1,9,14,8,17,3,12,4,0,6,5,2] [] Required := by
  refine collision 0 4 4 7 32 ?_
  decide +kernel

theorem step450000 : Forces 13 101 18 [1,9,14,8,0,3,12,4,17,6,5,2] [] Required := by
  refine collision 1 3 8 10 23 ?_
  decide +kernel

theorem step447196 : Forces 13 101 17 [1,9,14,8,0,3,12,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step449998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449999⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439406 : Forces 13 101 16 [1,9,14,8,0,3,12,4,0,6,5,2] [] Required := by
  refine advance 6 8 ?_ step447196
  decide +kernel

theorem step420376 : Forces 13 101 15 [1,9,14,8,0,3,12,4,0,6,5,2] [] Required := by
  refine advance 5 7 ?_ step439406
  decide +kernel

theorem step420377 : Forces 13 101 15 [1,9,0,8,14,3,12,4,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0xc98940a49c4a4c2c418820c2),(4,p 0x18c6)] ?_
  decide +kernel

theorem step420378 : Forces 13 101 15 [1,9,0,8,0,3,12,4,14,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step380817 : Forces 13 101 14 [1,9,0,8,0,3,12,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step420375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420376⟩, True.intro⟩, step420377⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420378⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308779 : Forces 13 101 13 [1,9,0,8,0,3,12,4,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step380817
  decide +kernel

theorem step308780 : Forces 13 101 13 [1,9,0,8,0,3,0,4,12,6,5,2] [] Required := by
  refine priced 9996 [(45,p 0x172ce62641483c618830c2),(128,p 0x172ce622414834618830c2),(45,p 0x1528e622394834618830c2),(21,p 0x1120e622394834418820c2),(12,p 0x1120e622314824418820c2),(907,p 0x1120e61e314824418820c2),(21,p 0x1120e61e314824318818c2),(317,p 0x1120e61e31481c318818c2),(66,p 0x448398314a1c318818c2),(140,p 0x3c7398314a1c318818c2)] ?_
  decide +kernel

theorem step215959 : Forces 13 101 12 [1,9,0,8,0,3,0,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step308776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308777⟩, True.intro⟩, step308778⟩, True.intro⟩, step308779⟩, True.intro⟩, step308780⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138862 : Forces 13 101 11 [1,9,0,8,0,3,0,4,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step215959
  decide +kernel

theorem step78521 : Forces 13 101 10 [1,9,0,8,0,3,0,4,0,6,5,2] [] Required := by
  refine advance 0 2 ?_ step138862
  decide +kernel

theorem step138863 : Forces 13 101 11 [1,0,9,8,0,3,0,4,0,6,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step138864 : Forces 13 101 11 [1,10,9,8,0,3,0,4,0,6,5,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step138865 : Forces 13 101 11 [1,0,9,8,10,3,0,4,0,6,5,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step138866 : Forces 13 101 11 [1,0,9,8,0,3,10,4,0,6,5,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step138867 : Forces 13 101 11 [1,0,9,8,0,3,0,4,10,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step78522 : Forces 13 101 10 [1,0,9,8,0,3,0,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step138863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step138864⟩, True.intro⟩, True.intro⟩, step138865⟩, True.intro⟩, step138866⟩, True.intro⟩, step138867⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78523 : Forces 13 101 10 [1,0,0,8,9,3,0,4,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0xc98941524e61072883906962082),(2,p 0x38a1082)] ?_
  decide +kernel

theorem step78524 : Forces 13 101 10 [1,0,0,8,0,3,9,4,0,6,5,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step78525 : Forces 13 101 10 [1,0,0,8,0,3,0,4,9,6,5,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step37244 : Forces 13 101 9 [1,0,0,8,0,3,0,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step78520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78521⟩, step78522⟩, True.intro⟩, step78523⟩, True.intro⟩, step78524⟩, True.intro⟩, step78525⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37245 : Forces 13 101 9 [1,0,0,0,8,3,0,4,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step37246 : Forces 13 101 9 [1,0,0,0,0,3,8,4,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step37247 : Forces 13 101 9 [1,0,0,0,0,3,0,4,8,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x4c939889e5962882),(1,p 0x4c839879a4922082),(1,p 0x44739869638e1882)] ?_
  decide +kernel

theorem step16707 : Forces 13 101 8 [1,0,0,0,0,3,0,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step37241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37242⟩, step37243⟩, step37244⟩, step37245⟩, True.intro⟩, step37246⟩, True.intro⟩, step37247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7710 : Forces 13 101 7 [1,0,0,0,0,3,0,4,0,6,5,2] [] Required := by
  refine advance 10 12 ?_ step16707
  decide +kernel

theorem step3025 : Forces 13 101 6 [1,0,0,0,0,3,0,0,4,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32c98a4994c939889e5962882),(1,p 0x32c98a4934c839879a4922082),(1,p 0xc98a51344739869638e1882)] ?_
  decide +kernel

theorem step16708 : Forces 13 101 8 [1,5,0,0,0,3,0,0,4,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc44f2c518828c2),(1,p 0x1964c5249a641cc3cd24418820c2),(1,p 0x64c5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step37248 : Forces 13 101 9 [1,5,7,0,0,3,0,0,4,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62278a41852082902),(1,p 0xcb262924d320e61e68841842082102),(1,p 0x3262944d11ce61a2908)] ?_
  decide +kernel

theorem step37249 : Forces 13 101 9 [1,5,7,8,0,3,0,0,4,0,0,2] [] Required := by
  refine priced 2 [(1,p 0x32a94a4933c7398314a)] ?_
  decide +kernel

theorem step37250 : Forces 13 101 9 [1,5,7,0,8,3,0,0,4,0,0,2] [] Required := by
  refine priced 9999 [(81,p 0x659314932a94730939478e41862083102),(163,p 0x659314932992730739478c41862083102),(163,p 0x65931492a992730739478c41862083102),(162,p 0x65931492a990730739468c41862083102),(2683,p 0x32a94a4933c73982108)] ?_
  decide +kernel

theorem step78526 : Forces 13 101 10 [1,5,7,0,0,3,8,0,4,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062278a41852082902),(1,p 0x6593149264a0e21061e68841842082102),(1,p 0xc98a51321071a2908)] ?_
  decide +kernel

theorem step78527 : Forces 13 101 10 [1,5,7,9,0,3,8,0,4,0,0,2] [] Required := by
  refine priced 20 [(1,p 0xcb2629254941c4a0c3c72903146),(1,p 0x65931492a4a0e25061e3948),(1,p 0x6593149264a0e25061e3948)] ?_
  decide +kernel

theorem step78528 : Forces 13 101 10 [1,5,7,0,9,3,8,0,4,0,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step78529 : Forces 13 101 10 [1,5,7,0,0,3,8,9,4,0,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step78530 : Forces 13 101 10 [1,5,7,0,0,3,8,0,4,9,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step78531 : Forces 13 101 10 [1,5,7,0,0,3,8,0,4,0,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step37251 : Forces 13 101 9 [1,5,7,0,0,3,8,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step78526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78527⟩, step78528⟩, True.intro⟩, True.intro⟩, step78529⟩, True.intro⟩, step78530⟩, step78531⟩, True.intro⟩
  decide +kernel

theorem step37252 : Forces 13 101 9 [1,5,7,0,0,3,0,8,4,0,0,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step37253 : Forces 13 101 9 [1,5,7,0,0,3,0,0,4,8,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step78532 : Forces 13 101 10 [1,5,7,0,0,3,0,0,4,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step78533 : Forces 13 101 10 [1,5,7,9,0,3,0,0,4,0,8,2] [] Required := by
  refine priced 2 [(1,p 0xa94a4933c7398314a)] ?_
  decide +kernel

theorem step78534 : Forces 13 101 10 [1,5,7,0,9,3,0,0,4,0,8,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step78535 : Forces 13 101 10 [1,5,7,0,0,3,9,0,4,0,8,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step78536 : Forces 13 101 10 [1,5,7,0,0,3,0,9,4,0,8,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step78537 : Forces 13 101 10 [1,5,7,0,0,3,0,0,4,9,8,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step37254 : Forces 13 101 9 [1,5,7,0,0,3,0,0,4,0,8,2] [] Required := by
  refine splitGap ?_ step78532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78533⟩, step78534⟩, True.intro⟩, step78535⟩, step78536⟩, True.intro⟩, step78537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16709 : Forces 13 101 8 [1,5,7,0,0,3,0,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step37248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37249⟩, step37250⟩, True.intro⟩, step37251⟩, step37252⟩, True.intro⟩, step37253⟩, step37254⟩, True.intro⟩
  decide +kernel

end Pure13L101
