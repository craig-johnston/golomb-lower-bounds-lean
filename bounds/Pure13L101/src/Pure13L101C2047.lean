import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step97362 : Forces 13 101 10 [4,1,0,0,0,3,0,7,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step249902 : Forces 13 101 12 [4,1,9,0,0,3,0,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step249903 : Forces 13 101 12 [4,1,9,11,0,3,0,7,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step249904 : Forces 13 101 12 [4,1,9,0,11,3,0,7,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step249905 : Forces 13 101 12 [4,1,9,0,0,3,11,7,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step346908 : Forces 13 101 13 [4,1,9,0,0,3,0,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step346909 : Forces 13 101 13 [4,1,9,12,0,3,0,7,11,0,6,2] [] Required := by
  refine priced 4 [(1,p 0xc94a49120e61a3148)] ?_
  decide +kernel

theorem step346910 : Forces 13 101 13 [4,1,9,0,12,3,0,7,11,0,6,2] [] Required := by
  refine priced 9998 [(714,p 0xc98a48c520992730839468c41862082902),(1429,p 0x5a943c73982108),(714,p 0x52943c73982108)] ?_
  decide +kernel

theorem step346911 : Forces 13 101 13 [4,1,9,0,0,3,12,7,11,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x18a50d24420c2104),(1,p 0x294a1a2108)] ?_
  decide +kernel

theorem step346912 : Forces 13 101 13 [4,1,9,0,0,3,0,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step249906 : Forces 13 101 12 [4,1,9,0,0,3,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step346908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step346909⟩, step346910⟩, True.intro⟩, step346911⟩, True.intro⟩, True.intro⟩, step346912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249907 : Forces 13 101 12 [4,1,9,0,0,3,0,7,0,11,6,2] [] Required := by
  refine priced 9999 [(333,p 0xc98941324e62268c41862083102),(667,p 0x5494a0890730d2c420c2104),(667,p 0x5494a088e730d24420c2104),(1333,p 0x992940f1ce61a2108)] ?_
  decide +kernel

theorem step163207 : Forces 13 101 11 [4,1,9,0,0,3,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step249902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step249903⟩, step249904⟩, True.intro⟩, step249905⟩, True.intro⟩, step249906⟩, step249907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97363 : Forces 13 101 10 [4,1,9,0,0,3,0,7,0,0,6,2] [] Required := by
  refine advance 1 3 ?_ step163207
  decide +kernel

theorem step163208 : Forces 13 101 11 [4,1,0,9,0,3,0,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step163209 : Forces 13 101 11 [4,1,10,9,0,3,0,7,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step163210 : Forces 13 101 11 [4,1,0,9,10,3,0,7,0,0,6,2] [] Required := by
  refine priced 9998 [(556,p 0x1964c4a0a94730939441c834618830c2),(277,p 0x1964c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step249908 : Forces 13 101 12 [4,1,0,9,0,3,10,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step249909 : Forces 13 101 12 [4,1,11,9,0,3,10,7,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step249910 : Forces 13 101 12 [4,1,0,9,11,3,10,7,0,0,6,2] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step346913 : Forces 13 101 13 [4,1,0,9,0,3,10,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346914 : Forces 13 101 13 [4,1,12,9,0,3,10,7,11,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step346915 : Forces 13 101 13 [4,1,0,9,12,3,10,7,11,0,6,2] [] Required := by
  refine priced 10001 [(755,p 0x19314918a40a51c528c34618828c2),(188,p 0x64c524529024418818c2),(378,p 0x294a0e18c4)] ?_
  decide +kernel

theorem step346916 : Forces 13 101 13 [4,1,0,9,0,3,10,7,11,12,6,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step249911 : Forces 13 101 12 [4,1,0,9,0,3,10,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step346913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346914⟩, True.intro⟩, step346915⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249912 : Forces 13 101 12 [4,1,0,9,0,3,10,7,0,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step163211 : Forces 13 101 11 [4,1,0,9,0,3,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step249908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249909⟩, True.intro⟩, step249910⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249911⟩, step249912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249913 : Forces 13 101 12 [4,1,0,9,0,3,0,7,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249914 : Forces 13 101 12 [4,1,11,9,0,3,0,7,10,0,6,2] [] Required := by
  refine priced 25 [(1,p 0xc98a48c52099273111ca40c51862883142),(4,p 0xc94a49120e61a2948)] ?_
  decide +kernel

theorem step249915 : Forces 13 101 12 [4,1,0,9,11,3,0,7,10,0,6,2] [] Required := by
  refine priced 9998 [(571,p 0xc98a48c520a94730939441c834618830c2),(286,p 0xc98a48c520992730839439c834618828c2)] ?_
  decide +kernel

theorem step346917 : Forces 13 101 13 [4,1,0,9,0,3,11,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346918 : Forces 13 101 13 [4,1,12,9,0,3,11,7,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step346919 : Forces 13 101 13 [4,1,0,9,12,3,11,7,10,0,6,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step346920 : Forces 13 101 13 [4,1,0,9,0,3,11,7,10,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step249916 : Forces 13 101 12 [4,1,0,9,0,3,11,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step346917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346918⟩, True.intro⟩, step346919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249917 : Forces 13 101 12 [4,1,0,9,0,3,0,7,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step163212 : Forces 13 101 11 [4,1,0,9,0,3,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step249913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249914⟩, True.intro⟩, step249915⟩, True.intro⟩, step249916⟩, True.intro⟩, True.intro⟩, step249917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249918 : Forces 13 101 12 [4,1,0,9,0,3,0,7,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249919 : Forces 13 101 12 [4,1,11,9,0,3,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step346921 : Forces 13 101 13 [4,1,0,9,11,3,0,7,0,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step346922 : Forces 13 101 13 [4,1,12,9,11,3,0,7,0,10,6,2] [] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step402838 : Forces 13 101 14 [4,1,0,9,11,3,12,7,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step402839 : Forces 13 101 14 [4,1,13,9,11,3,12,7,0,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step402840 : Forces 13 101 14 [4,1,0,9,11,3,12,7,13,10,6,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step346923 : Forces 13 101 13 [4,1,0,9,11,3,12,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step402838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402839⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402841 : Forces 13 101 14 [4,1,0,9,11,3,0,7,12,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step402842 : Forces 13 101 14 [4,1,13,9,11,3,0,7,12,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step402843 : Forces 13 101 14 [4,1,0,9,11,3,13,7,12,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step346924 : Forces 13 101 13 [4,1,0,9,11,3,0,7,12,10,6,2] [] Required := by
  refine splitGap ?_ step402841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402842⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249920 : Forces 13 101 12 [4,1,0,9,11,3,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step346921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346922⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346923⟩, True.intro⟩, step346924⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249921 : Forces 13 101 12 [4,1,0,9,0,3,11,7,0,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step249922 : Forces 13 101 12 [4,1,0,9,0,3,0,7,11,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step163213 : Forces 13 101 11 [4,1,0,9,0,3,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step249918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249919⟩, True.intro⟩, step249920⟩, True.intro⟩, step249921⟩, True.intro⟩, step249922⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97364 : Forces 13 101 10 [4,1,0,9,0,3,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step163208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163209⟩, True.intro⟩, step163210⟩, True.intro⟩, step163211⟩, True.intro⟩, step163212⟩, step163213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163214 : Forces 13 101 11 [4,1,0,0,9,3,0,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step163215 : Forces 13 101 11 [4,1,10,0,9,3,0,7,0,0,6,2] [] Required := by
  refine priced 10005 [(556,p 0x1964c4a0992730939478c41862083102),(555,p 0x2e4a523c73982108),(1667,p 0xb92948739c2108),(555,p 0xa92948739c2108),(1111,p 0x94a439ce)] ?_
  decide +kernel

theorem step163216 : Forces 13 101 11 [4,1,0,10,9,3,0,7,0,0,6,2] [] Required := by
  refine priced 12 [(1,p 0x1964c4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step163217 : Forces 13 101 11 [4,1,0,0,9,3,10,7,0,0,6,2] [] Required := by
  refine priced 9999 [(196,p 0x1964c4a0624e292612929134618828c2),(392,p 0x1964c4a0524e252612929134618828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step249923 : Forces 13 101 12 [4,1,0,0,9,3,0,7,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step249924 : Forces 13 101 12 [4,1,11,0,9,3,0,7,10,0,6,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step249925 : Forces 13 101 12 [4,1,0,11,9,3,0,7,10,0,6,2] [] Required := by
  refine priced 9998 [(571,p 0xc98a48c520a94730939441c834618830c2),(286,p 0xc98a48c520992730839439c834618828c2)] ?_
  decide +kernel

theorem step249926 : Forces 13 101 12 [4,1,0,0,9,3,11,7,10,0,6,2] [] Required := by
  refine priced 9999 [(476,p 0x64c5246290314714a31134618830c2),(476,p 0x19314914a40d24418820c2),(477,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step249927 : Forces 13 101 12 [4,1,0,0,9,3,0,7,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step163218 : Forces 13 101 11 [4,1,0,0,9,3,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step249923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249924⟩, step249925⟩, True.intro⟩, True.intro⟩, step249926⟩, True.intro⟩, True.intro⟩, step249927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249928 : Forces 13 101 12 [4,1,0,0,9,3,0,7,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step249929 : Forces 13 101 12 [4,1,11,0,9,3,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step402844 : Forces 13 101 14 [4,1,0,11,9,3,0,7,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step402845 : Forces 13 101 14 [4,1,13,11,9,3,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step402846 : Forces 13 101 14 [4,1,0,11,9,3,13,7,0,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step402847 : Forces 13 101 14 [4,1,0,11,9,3,0,7,13,10,6,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step346925 : Forces 13 101 13 [4,1,0,11,9,3,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step402844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402845⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402846⟩, True.intro⟩, step402847⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249930 : Forces 13 101 12 [4,1,0,11,9,3,0,7,0,10,6,2] [] Required := by
  refine advance 4 6 ?_ step346925
  decide +kernel

theorem step249931 : Forces 13 101 12 [4,1,0,0,9,3,11,7,0,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step249932 : Forces 13 101 12 [4,1,0,0,9,3,0,7,11,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step163219 : Forces 13 101 11 [4,1,0,0,9,3,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step249928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249929⟩, step249930⟩, True.intro⟩, True.intro⟩, step249931⟩, True.intro⟩, step249932⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97365 : Forces 13 101 10 [4,1,0,0,9,3,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step163214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163215⟩, step163216⟩, True.intro⟩, True.intro⟩, step163217⟩, True.intro⟩, step163218⟩, step163219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163220 : Forces 13 101 11 [4,1,0,0,0,3,9,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step163221 : Forces 13 101 11 [4,1,10,0,0,3,9,7,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x32992940d24420c2104),(1,p 0x55325281a2108)] ?_
  decide +kernel

theorem step249933 : Forces 13 101 12 [4,1,0,10,0,3,9,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step249934 : Forces 13 101 12 [4,1,11,10,0,3,9,7,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step249935 : Forces 13 101 12 [4,1,0,10,11,3,9,7,0,0,6,2] [] Required := by
  refine priced 10005 [(556,p 0x65931281493894984a4a34618830c2),(1111,p 0xca64a501c318818c2),(1111,p 0x2a4a52)] ?_
  decide +kernel

theorem step249936 : Forces 13 101 12 [4,1,0,10,0,3,9,7,11,0,6,2] [] Required := by
  refine priced 10002 [(556,p 0x326292294822394824418820c2),(555,p 0x32629229481e394824418820c2),(556,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step249937 : Forces 13 101 12 [4,1,0,10,0,3,9,7,0,11,6,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step163222 : Forces 13 101 11 [4,1,0,10,0,3,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step249933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249934⟩, True.intro⟩, step249935⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249936⟩, step249937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163223 : Forces 13 101 11 [4,1,0,0,10,3,9,7,0,0,6,2] [] Required := by
  refine priced 9999 [(196,p 0x1964c4a0624e292612929134618828c2),(392,p 0x1964c4a0524e252612929134618828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step163224 : Forces 13 101 11 [4,1,0,0,0,3,9,7,10,0,6,2] [] Required := by
  refine priced 9999 [(147,p 0x19314918a40c51c628c4d33c718830c2),(1029,p 0x64c524529044d24418820c2),(589,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step163225 : Forces 13 101 11 [4,1,0,0,0,3,9,7,0,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step97366 : Forces 13 101 10 [4,1,0,0,0,3,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step163220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163221⟩, step163222⟩, step163223⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163224⟩, step163225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163226 : Forces 13 101 11 [4,1,0,0,0,3,0,7,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step346926 : Forces 13 101 13 [4,1,10,0,0,3,0,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step402848 : Forces 13 101 14 [4,1,10,12,0,3,0,7,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step402849 : Forces 13 101 14 [4,1,10,12,13,3,0,7,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step402850 : Forces 13 101 14 [4,1,10,12,0,3,13,7,9,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step402851 : Forces 13 101 14 [4,1,10,12,0,3,0,7,9,13,6,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step346927 : Forces 13 101 13 [4,1,10,12,0,3,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step402848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402849⟩, True.intro⟩, step402850⟩, True.intro⟩, True.intro⟩, step402851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346928 : Forces 13 101 13 [4,1,10,0,12,3,0,7,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step346929 : Forces 13 101 13 [4,1,10,0,0,3,12,7,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step346930 : Forces 13 101 13 [4,1,10,0,0,3,0,7,9,12,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x1120e61a58841842082102),(1428,p 0xf1ce61a2108),(1429,p 0x1ce71a2108)] ?_
  decide +kernel

theorem step249938 : Forces 13 101 12 [4,1,10,0,0,3,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step346926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step346927⟩, step346928⟩, True.intro⟩, step346929⟩, True.intro⟩, True.intro⟩, step346930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163227 : Forces 13 101 11 [4,1,10,0,0,3,0,7,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step249938
  decide +kernel

theorem step249939 : Forces 13 101 12 [4,1,0,10,0,3,0,7,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249940 : Forces 13 101 12 [4,1,11,10,0,3,0,7,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step346931 : Forces 13 101 13 [4,1,0,10,11,3,0,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step346932 : Forces 13 101 13 [4,1,12,10,11,3,0,7,9,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step346933 : Forces 13 101 13 [4,1,0,10,11,3,12,7,9,0,6,2] [] Required := by
  refine priced 10001 [(755,p 0x19314918a40a51c528c34618828c2),(188,p 0x64c524529024418818c2),(378,p 0x294a0e18c4)] ?_
  decide +kernel

theorem step346934 : Forces 13 101 13 [4,1,0,10,11,3,0,7,9,12,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step249941 : Forces 13 101 12 [4,1,0,10,11,3,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step346931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346932⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346933⟩, True.intro⟩, True.intro⟩, step346934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346935 : Forces 13 101 13 [4,1,0,10,0,3,11,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346936 : Forces 13 101 13 [4,1,12,10,0,3,11,7,9,0,6,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step346937 : Forces 13 101 13 [4,1,0,10,12,3,11,7,9,0,6,2] [] Required := by
  refine priced 10001 [(755,p 0x19314918a40a51c528c34618828c2),(188,p 0x64c524529024418818c2),(378,p 0x294a0e18c4)] ?_
  decide +kernel

theorem step346938 : Forces 13 101 13 [4,1,0,10,0,3,11,7,9,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step249942 : Forces 13 101 12 [4,1,0,10,0,3,11,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step346935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346936⟩, True.intro⟩, step346937⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249943 : Forces 13 101 12 [4,1,0,10,0,3,0,7,9,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step163228 : Forces 13 101 11 [4,1,0,10,0,3,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step249939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249940⟩, True.intro⟩, step249941⟩, True.intro⟩, step249942⟩, True.intro⟩, True.intro⟩, step249943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249944 : Forces 13 101 12 [4,1,0,0,10,3,0,7,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step249945 : Forces 13 101 12 [4,1,11,0,10,3,0,7,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step346939 : Forces 13 101 13 [4,1,0,11,10,3,0,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step346940 : Forces 13 101 13 [4,1,12,11,10,3,0,7,9,0,6,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step346941 : Forces 13 101 13 [4,1,0,11,10,3,12,7,9,0,6,2] [] Required := by
  refine priced 10001 [(755,p 0x19314918a40a51c528c34618828c2),(188,p 0x64c524529024418818c2),(378,p 0x294a0e18c4)] ?_
  decide +kernel

theorem step346942 : Forces 13 101 13 [4,1,0,11,10,3,0,7,9,12,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step249946 : Forces 13 101 12 [4,1,0,11,10,3,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step346939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346940⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346941⟩, True.intro⟩, True.intro⟩, step346942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249947 : Forces 13 101 12 [4,1,0,0,10,3,11,7,9,0,6,2] [] Required := by
  refine priced 9999 [(476,p 0x64c5246290314714a31134618830c2),(476,p 0x19314914a40d24418820c2),(477,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step346943 : Forces 13 101 13 [4,1,0,0,10,3,0,7,9,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step346944 : Forces 13 101 13 [4,1,12,0,10,3,0,7,9,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step431552 : Forces 13 101 15 [4,1,0,12,10,3,0,7,9,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step431553 : Forces 13 101 15 [4,1,14,12,10,3,0,7,9,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step431554 : Forces 13 101 15 [4,1,0,12,10,3,14,7,9,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step402852 : Forces 13 101 14 [4,1,0,12,10,3,0,7,9,11,6,2] [] Required := by
  refine splitGap ?_ step431552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431553⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346945 : Forces 13 101 13 [4,1,0,12,10,3,0,7,9,11,6,2] [] Required := by
  refine advance 4 6 ?_ step402852
  decide +kernel

theorem step346946 : Forces 13 101 13 [4,1,0,0,10,3,12,7,9,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step249948 : Forces 13 101 12 [4,1,0,0,10,3,0,7,9,11,6,2] [] Required := by
  refine splitGap ?_ step346943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346944⟩, step346945⟩, True.intro⟩, True.intro⟩, step346946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163229 : Forces 13 101 11 [4,1,0,0,10,3,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step249944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249945⟩, step249946⟩, True.intro⟩, True.intro⟩, step249947⟩, True.intro⟩, True.intro⟩, step249948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163230 : Forces 13 101 11 [4,1,0,0,0,3,10,7,9,0,6,2] [] Required := by
  refine priced 9999 [(147,p 0x19314918a40c51c628c4d33c718830c2),(1029,p 0x64c524529044d24418820c2),(589,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step163231 : Forces 13 101 11 [4,1,0,0,0,3,0,7,9,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step97367 : Forces 13 101 10 [4,1,0,0,0,3,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step163226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163227⟩, step163228⟩, step163229⟩, True.intro⟩, step163230⟩, True.intro⟩, True.intro⟩, step163231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163232 : Forces 13 101 11 [4,1,0,0,0,3,0,7,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step163233 : Forces 13 101 11 [4,1,10,0,0,3,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step249949 : Forces 13 101 12 [4,1,0,10,0,3,0,7,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249950 : Forces 13 101 12 [4,1,11,10,0,3,0,7,0,9,6,2] [] Required := by
  refine priced 9999 [(333,p 0x64c4a0992731118a40c51862883142),(667,p 0xa92941120e61a2948),(667,p 0x2a4a50447398314a),(1333,p 0x264a503c7398314a)] ?_
  decide +kernel

theorem step346947 : Forces 13 101 13 [4,1,0,10,11,3,0,7,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step346948 : Forces 13 101 13 [4,1,12,10,11,3,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step346949 : Forces 13 101 13 [4,1,0,10,11,3,12,7,0,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step346950 : Forces 13 101 13 [4,1,0,10,11,3,0,7,12,9,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step249951 : Forces 13 101 12 [4,1,0,10,11,3,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step346947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346948⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346949⟩, True.intro⟩, step346950⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346951 : Forces 13 101 13 [4,1,0,10,0,3,11,7,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step346952 : Forces 13 101 13 [4,1,12,10,0,3,11,7,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step346953 : Forces 13 101 13 [4,1,0,10,12,3,11,7,0,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step346954 : Forces 13 101 13 [4,1,0,10,0,3,11,7,12,9,6,2] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step249952 : Forces 13 101 12 [4,1,0,10,0,3,11,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step346951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346952⟩, True.intro⟩, step346953⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346954⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249953 : Forces 13 101 12 [4,1,0,10,0,3,0,7,11,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step163234 : Forces 13 101 11 [4,1,0,10,0,3,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step249949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249950⟩, True.intro⟩, step249951⟩, True.intro⟩, step249952⟩, True.intro⟩, step249953⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249954 : Forces 13 101 12 [4,1,0,0,10,3,0,7,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step249955 : Forces 13 101 12 [4,1,11,0,10,3,0,7,0,9,6,2] [] Required := by
  refine priced 9998 [(714,p 0x64c4a0992730839468c41862082902),(357,p 0x2a4a503c73982108),(1786,p 0x4a523c73982108)] ?_
  decide +kernel

theorem step346955 : Forces 13 101 13 [4,1,0,11,10,3,0,7,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step346956 : Forces 13 101 13 [4,1,12,11,10,3,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step346957 : Forces 13 101 13 [4,1,0,11,10,3,12,7,0,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step346958 : Forces 13 101 13 [4,1,0,11,10,3,0,7,12,9,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step249956 : Forces 13 101 12 [4,1,0,11,10,3,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step346955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346956⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346957⟩, True.intro⟩, step346958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249957 : Forces 13 101 12 [4,1,0,0,10,3,11,7,0,9,6,2] [] Required := by
  refine priced 9999 [(1667,p 0xa92940b1c318818c2),(1666,p 0xa9294091c318818c2)] ?_
  decide +kernel

theorem step346959 : Forces 13 101 13 [4,1,0,0,10,3,0,7,11,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step346960 : Forces 13 101 13 [4,1,12,0,10,3,0,7,11,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step431555 : Forces 13 101 15 [4,1,0,12,10,3,0,7,11,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step431556 : Forces 13 101 15 [4,1,14,12,10,3,0,7,11,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step431557 : Forces 13 101 15 [4,1,0,12,10,3,14,7,11,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step402853 : Forces 13 101 14 [4,1,0,12,10,3,0,7,11,9,6,2] [] Required := by
  refine splitGap ?_ step431555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431556⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346961 : Forces 13 101 13 [4,1,0,12,10,3,0,7,11,9,6,2] [] Required := by
  refine advance 4 6 ?_ step402853
  decide +kernel

theorem step346962 : Forces 13 101 13 [4,1,0,0,10,3,12,7,11,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step249958 : Forces 13 101 12 [4,1,0,0,10,3,0,7,11,9,6,2] [] Required := by
  refine splitGap ?_ step346959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346960⟩, step346961⟩, True.intro⟩, True.intro⟩, step346962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163235 : Forces 13 101 11 [4,1,0,0,10,3,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step249954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249955⟩, step249956⟩, True.intro⟩, True.intro⟩, step249957⟩, True.intro⟩, step249958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163236 : Forces 13 101 11 [4,1,0,0,0,3,10,7,0,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step163237 : Forces 13 101 11 [4,1,0,0,0,3,0,7,10,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step97368 : Forces 13 101 10 [4,1,0,0,0,3,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step163232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163233⟩, step163234⟩, step163235⟩, True.intro⟩, step163236⟩, True.intro⟩, step163237⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47454 : Forces 13 101 9 [4,1,0,0,0,3,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step97362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97363⟩, step97364⟩, step97365⟩, True.intro⟩, step97366⟩, True.intro⟩, step97367⟩, step97368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20694 : Forces 13 101 8 [4,1,0,0,0,3,0,7,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step47454
  decide +kernel

end Pure13L101
