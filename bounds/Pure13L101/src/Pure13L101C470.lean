import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13089 : Forces 13 101 8 [1,4,0,0,0,6,0,0,2,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc44f2c518828c2),(1,p 0x1964c5249a641cc3cd24418820c2),(1,p 0x64c5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step28599 : Forces 13 101 9 [1,4,7,0,0,6,0,0,2,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62278a41852082902),(1,p 0xcb262924d320e61e68841842082102),(1,p 0x3262944d11ce61a2908)] ?_
  decide +kernel

theorem step28600 : Forces 13 101 9 [1,4,7,8,0,6,0,0,2,0,0,3] [] Required := by
  refine priced 10001 [(667,p 0xcb2629255324e61a2948),(2666,p 0xcaa52924cf1ce61a2948)] ?_
  decide +kernel

theorem step28601 : Forces 13 101 9 [1,4,7,0,8,6,0,0,2,0,0,3] [] Required := by
  refine priced 9999 [(769,p 0x65931492a992730739468c41852082902),(2308,p 0x32a94a4933c73982108)] ?_
  decide +kernel

theorem step28602 : Forces 13 101 9 [1,4,7,0,0,6,8,0,2,0,0,3] [] Required := by
  refine priced 10000 [(312,p 0x65931492a4a0e25061e68a41852082902),(938,p 0x65931492a4a0e25061e68a41842082102),(625,p 0xcaa529225081a2108),(625,p 0xc5ac294a)] ?_
  decide +kernel

theorem step28603 : Forces 13 101 9 [1,4,7,0,0,6,0,8,2,0,0,3] [] Required := by
  refine priced 10001 [(566,p 0x659314918a41528e62678c41862083102),(189,p 0x32a94a4931ce61a2108),(1698,p 0xcaa52921ce7162108),(755,p 0x18b58739c2108)] ?_
  decide +kernel

theorem step28604 : Forces 13 101 9 [1,4,7,0,0,6,0,0,2,8,0,3] [] Required := by
  refine priced 10003 [(68,p 0x64c5a862d265528e62678e41862083102),(476,p 0x64c5a862d25d524e61e68a41842082102),(817,p 0x64c5a862d25531ce61e68a41842082102),(374,p 0x18b5933c7398314a),(476,p 0x16b58739c294a)] ?_
  decide +kernel

theorem step28605 : Forces 13 101 9 [1,4,7,0,0,6,0,0,2,0,8,3] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step13090 : Forces 13 101 8 [1,4,7,0,0,6,0,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step28599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28600⟩, step28601⟩, True.intro⟩, step28602⟩, step28603⟩, True.intro⟩, step28604⟩, step28605⟩, True.intro⟩
  decide +kernel

theorem step28606 : Forces 13 101 9 [1,4,0,7,0,6,0,0,2,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62239482c518828c2),(1,p 0xcb262924d320e61e314824418820c2),(1,p 0x3262944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step28607 : Forces 13 101 9 [1,4,8,7,0,6,0,0,2,0,0,3] [] Required := by
  refine priced 10001 [(667,p 0xcb2629255324e61a2948),(2666,p 0xcaa52924cf1ce61a2948)] ?_
  decide +kernel

theorem step28608 : Forces 13 101 9 [1,4,0,7,8,6,0,0,2,0,0,3] [] Required := by
  refine priced 9998 [(833,p 0x659314932a92730939439c834618830c2),(834,p 0x1954a52439ce)] ?_
  decide +kernel

theorem step28609 : Forces 13 101 9 [1,4,0,7,0,6,8,0,2,0,0,3] [] Required := by
  refine priced 7 [(1,p 0x65931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step28610 : Forces 13 101 9 [1,4,0,7,0,6,0,8,2,0,0,3] [] Required := by
  refine priced 10001 [(556,p 0x659314918a41524e622394834518828c2),(370,p 0x659314918a41524e62231482c518828c2),(185,p 0x657294914a41324e61a294824418820c2)] ?_
  decide +kernel

theorem step28611 : Forces 13 101 9 [1,4,0,7,0,6,0,0,2,8,0,3] [] Required := by
  refine priced 80 [(5,p 0x64c5a862d265524e61e394834518828c2),(1,p 0x64c5a862d265524e61e394824418820c2),(4,p 0x64c5a862d25531ce61e314824418820c2),(4,p 0x18b58739c294a)] ?_
  decide +kernel

theorem step61096 : Forces 13 101 10 [1,4,0,7,0,6,0,0,2,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step61097 : Forces 13 101 10 [1,4,9,7,0,6,0,0,2,0,8,3] [] Required := by
  refine priced 8 [(1,p 0x1931492e992730f18a40a51852882942)] ?_
  decide +kernel

theorem step113787 : Forces 13 101 11 [1,4,0,7,9,6,0,0,2,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step113788 : Forces 13 101 11 [1,4,10,7,9,6,0,0,2,0,8,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step113789 : Forces 13 101 11 [1,4,0,7,9,6,10,0,2,0,8,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step113790 : Forces 13 101 11 [1,4,0,7,9,6,0,10,2,0,8,3] [] Required := by
  refine priced 28 [(1,p 0xc98a48c520a92730939441c834518828c2),(2,p 0x64c52462904c939841ca2c518828c2)] ?_
  decide +kernel

theorem step113791 : Forces 13 101 11 [1,4,0,7,9,6,0,0,2,10,8,3] [] Required := by
  refine priced 20 [(1,p 0x32a92730739439c834518828c2),(1,p 0x2a98e730739439c824418820c2),(1,p 0x154c739839ca24318818c2)] ?_
  decide +kernel

theorem step61098 : Forces 13 101 10 [1,4,0,7,9,6,0,0,2,0,8,3] [] Required := by
  refine splitGap ?_ step113787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113788⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113789⟩, step113790⟩, True.intro⟩, step113791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61099 : Forces 13 101 10 [1,4,0,7,0,6,9,0,2,0,8,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step61100 : Forces 13 101 10 [1,4,0,7,0,6,0,9,2,0,8,3] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step61101 : Forces 13 101 10 [1,4,0,7,0,6,0,0,2,9,8,3] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step28612 : Forces 13 101 9 [1,4,0,7,0,6,0,0,2,0,8,3] [] Required := by
  refine splitGap ?_ step61096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61097⟩, True.intro⟩, step61098⟩, True.intro⟩, step61099⟩, step61100⟩, True.intro⟩, step61101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13091 : Forces 13 101 8 [1,4,0,7,0,6,0,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step28606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28607⟩, True.intro⟩, step28608⟩, True.intro⟩, step28609⟩, step28610⟩, True.intro⟩, step28611⟩, step28612⟩, True.intro⟩
  decide +kernel

theorem step28613 : Forces 13 101 9 [1,4,0,0,7,6,0,0,2,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f2c518828c2),(1,p 0xcb262924d320e60e728d24418820c2),(1,p 0x19314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step28614 : Forces 13 101 9 [1,4,8,0,7,6,0,0,2,0,0,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step28615 : Forces 13 101 9 [1,4,0,8,7,6,0,0,2,0,0,3] [] Required := by
  refine priced 9998 [(833,p 0x659314932a92730939439c834618830c2),(834,p 0x1954a52439ce)] ?_
  decide +kernel

theorem step61102 : Forces 13 101 10 [1,4,0,0,7,6,8,0,2,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step61103 : Forces 13 101 10 [1,4,9,0,7,6,8,0,2,0,0,3] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step61104 : Forces 13 101 10 [1,4,0,9,7,6,8,0,2,0,0,3] [] Required := by
  refine priced 10001 [(435,p 0x1964c524c9483894184a0a34618828c2),(217,p 0xcb2629254941c4a0c2c518820c2),(218,p 0xcb2629254941c4a0c24418820c2),(434,p 0x6593149264a0e24418818c2),(1305,p 0x5ad6)] ?_
  decide +kernel

theorem step61105 : Forces 13 101 10 [1,4,0,0,7,6,8,9,2,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x659314918a40f2c518828c2),(1,p 0x32c98a48d24418820c2),(1,p 0xc98a50b1c318818c2)] ?_
  decide +kernel

theorem step61106 : Forces 13 101 10 [1,4,0,0,7,6,8,0,2,9,0,3] [] Required := by
  refine priced 10002 [(588,p 0x3262d4316932520e290612828f34618830c2),(294,p 0xc98b50c5a4992838d24318818c2),(589,p 0x3262d4316912840b1c318818c2)] ?_
  decide +kernel

theorem step113792 : Forces 13 101 11 [1,4,0,0,7,6,8,0,2,0,9,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step113793 : Forces 13 101 11 [1,4,10,0,7,6,8,0,2,0,9,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step113794 : Forces 13 101 11 [1,4,0,10,7,6,8,0,2,0,9,3] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step113795 : Forces 13 101 11 [1,4,0,0,7,6,8,10,2,0,9,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step113796 : Forces 13 101 11 [1,4,0,0,7,6,8,0,2,10,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step61107 : Forces 13 101 10 [1,4,0,0,7,6,8,0,2,0,9,3] [] Required := by
  refine splitGap ?_ step113792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113793⟩, step113794⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113795⟩, True.intro⟩, step113796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28616 : Forces 13 101 9 [1,4,0,0,7,6,8,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step61102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61103⟩, step61104⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61105⟩, True.intro⟩, step61106⟩, step61107⟩, True.intro⟩
  decide +kernel

theorem step28617 : Forces 13 101 9 [1,4,0,0,7,6,0,8,2,0,0,3] [] Required := by
  refine priced 10000 [(318,p 0x659314918a41528e612729134618830c2),(186,p 0x659314918a41528e612728d34518828c2),(239,p 0x659314918a41524e610728d34518828c2),(185,p 0x659314918a41524e610728d2c418820c2),(213,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step28618 : Forces 13 101 9 [1,4,0,0,7,6,0,0,2,8,0,3] [] Required := by
  refine priced 9999 [(103,p 0x64c5a862d265928e614728f34618830c2),(464,p 0x64c5a862d265528e612728f34618830c2),(309,p 0x64c5a862d254f1ce60e728d24318818c2),(258,p 0x64c5a862d254f1ce60e728b24318818c2),(309,p 0x64c5a862d24cf1ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step61108 : Forces 13 101 10 [1,4,0,0,7,6,0,0,2,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step61109 : Forces 13 101 10 [1,4,9,0,7,6,0,0,2,0,8,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step113797 : Forces 13 101 11 [1,4,0,9,7,6,0,0,2,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step113798 : Forces 13 101 11 [1,4,10,9,7,6,0,0,2,0,8,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step113799 : Forces 13 101 11 [1,4,0,9,7,6,10,0,2,0,8,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step113800 : Forces 13 101 11 [1,4,0,9,7,6,0,10,2,0,8,3] [] Required := by
  refine priced 28 [(1,p 0xc98a48c520a92730939441c834518828c2),(2,p 0x64c52462904c939841ca2c518828c2)] ?_
  decide +kernel

theorem step113801 : Forces 13 101 11 [1,4,0,9,7,6,0,0,2,10,8,3] [] Required := by
  refine priced 10001 [(1333,p 0x154c739839ca24318818c2),(667,p 0x153c739839ca24318818c2),(667,p 0x99e39cc1c318818c2)] ?_
  decide +kernel

theorem step61110 : Forces 13 101 10 [1,4,0,9,7,6,0,0,2,0,8,3] [] Required := by
  refine splitGap ?_ step113797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113798⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113799⟩, step113800⟩, True.intro⟩, step113801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113802 : Forces 13 101 11 [1,4,0,0,7,6,9,0,2,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step113803 : Forces 13 101 11 [1,4,10,0,7,6,9,0,2,0,8,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step269479 : Forces 13 101 13 [1,4,0,10,7,6,9,0,2,0,8,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269480 : Forces 13 101 13 [1,4,12,10,7,6,9,0,2,0,8,3] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step269481 : Forces 13 101 13 [1,4,0,10,7,6,9,12,2,0,8,3] [] Required := by
  refine collision 3 6 6 9 23 ?_
  decide +kernel

theorem step269482 : Forces 13 101 13 [1,4,0,10,7,6,9,0,2,12,8,3] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step181635 : Forces 13 101 12 [1,4,0,10,7,6,9,0,2,0,8,3] [] Required := by
  refine splitGap ?_ step269479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269481⟩, True.intro⟩, step269482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113804 : Forces 13 101 11 [1,4,0,10,7,6,9,0,2,0,8,3] [] Required := by
  refine advance 10 12 ?_ step181635
  decide +kernel

theorem step113805 : Forces 13 101 11 [1,4,0,0,7,6,9,10,2,0,8,3] [] Required := by
  refine priced 8 [(1,p 0x19314916a40d24418820c2),(2,p 0x1218c6)] ?_
  decide +kernel

theorem step113806 : Forces 13 101 11 [1,4,0,0,7,6,9,0,2,10,8,3] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step61111 : Forces 13 101 10 [1,4,0,0,7,6,9,0,2,0,8,3] [] Required := by
  refine splitGap ?_ step113802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113803⟩, step113804⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113805⟩, True.intro⟩, step113806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61112 : Forces 13 101 10 [1,4,0,0,7,6,0,9,2,0,8,3] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step61113 : Forces 13 101 10 [1,4,0,0,7,6,0,0,2,9,8,3] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step28619 : Forces 13 101 9 [1,4,0,0,7,6,0,0,2,0,8,3] [] Required := by
  refine splitGap ?_ step61108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61109⟩, step61110⟩, True.intro⟩, True.intro⟩, step61111⟩, step61112⟩, True.intro⟩, step61113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13092 : Forces 13 101 8 [1,4,0,0,7,6,0,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step28613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28614⟩, step28615⟩, True.intro⟩, True.intro⟩, step28616⟩, step28617⟩, True.intro⟩, step28618⟩, step28619⟩, True.intro⟩
  decide +kernel

theorem step28620 : Forces 13 101 9 [1,4,0,0,0,6,7,0,2,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step28621 : Forces 13 101 9 [1,4,8,0,0,6,7,0,2,0,0,3] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step28622 : Forces 13 101 9 [1,4,0,8,0,6,7,0,2,0,0,3] [] Required := by
  refine priced 7 [(1,p 0x65931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step61114 : Forces 13 101 10 [1,4,0,0,8,6,7,0,2,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step61115 : Forces 13 101 10 [1,4,9,0,8,6,7,0,2,0,0,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step61116 : Forces 13 101 10 [1,4,0,9,8,6,7,0,2,0,0,3] [] Required := by
  refine priced 10001 [(435,p 0x1964c524c9483894184a0a34618828c2),(217,p 0xcb2629254941c4a0c2c518820c2),(218,p 0xcb2629254941c4a0c24418820c2),(434,p 0x6593149264a0e24418818c2),(1305,p 0x5ad6)] ?_
  decide +kernel

theorem step61117 : Forces 13 101 10 [1,4,0,0,8,6,7,9,2,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x659314918a40f2c518828c2),(1,p 0x32c98a48d24418820c2),(1,p 0xc98a50b1c318818c2)] ?_
  decide +kernel

theorem step61118 : Forces 13 101 10 [1,4,0,0,8,6,7,0,2,9,0,3] [] Required := by
  refine priced 10002 [(588,p 0x3262d4316932520e290612828f34618830c2),(294,p 0xc98b50c5a4992838d24318818c2),(589,p 0x3262d4316912840b1c318818c2)] ?_
  decide +kernel

theorem step113807 : Forces 13 101 11 [1,4,0,0,8,6,7,0,2,0,9,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step113808 : Forces 13 101 11 [1,4,10,0,8,6,7,0,2,0,9,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step113809 : Forces 13 101 11 [1,4,0,10,8,6,7,0,2,0,9,3] [] Required := by
  refine priced 4998 [(96,p 0xc98a499310718830a4144a083c718838c2),(32,p 0xc98a4992d071483094144a083c718838c2),(513,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step113810 : Forces 13 101 11 [1,4,0,0,8,6,7,10,2,0,9,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step113811 : Forces 13 101 11 [1,4,0,0,8,6,7,0,2,10,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step61119 : Forces 13 101 10 [1,4,0,0,8,6,7,0,2,0,9,3] [] Required := by
  refine splitGap ?_ step113807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113808⟩, step113809⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113810⟩, True.intro⟩, step113811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28623 : Forces 13 101 9 [1,4,0,0,8,6,7,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step61114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61115⟩, step61116⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61117⟩, True.intro⟩, step61118⟩, step61119⟩, True.intro⟩
  decide +kernel

theorem step28624 : Forces 13 101 9 [1,4,0,0,0,6,7,8,2,0,0,3] [] Required := by
  refine priced 10000 [(435,p 0x32c98a48c520528e4cf34618828c2),(217,p 0x1964c52452903cd2c518820c2),(218,p 0x1964c52452903cd24418820c2),(434,p 0xcb262923cb24418818c2),(1305,p 0x5ad6)] ?_
  decide +kernel

theorem step28625 : Forces 13 101 9 [1,4,0,0,0,6,7,0,2,8,0,3] [] Required := by
  refine priced 10002 [(833,p 0x64c5a862d254941c4a0c3cd24418820c2),(834,p 0x3262d431692a4a0e3cd24418820c2)] ?_
  decide +kernel

theorem step61120 : Forces 13 101 10 [1,4,0,0,0,6,7,0,2,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step61121 : Forces 13 101 10 [1,4,9,0,0,6,7,0,2,0,8,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step61122 : Forces 13 101 10 [1,4,0,9,0,6,7,0,2,0,8,3] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e39482c418820c2),(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step113812 : Forces 13 101 11 [1,4,0,0,9,6,7,0,2,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step113813 : Forces 13 101 11 [1,4,10,0,9,6,7,0,2,0,8,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step113814 : Forces 13 101 11 [1,4,0,10,9,6,7,0,2,0,8,3] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step113815 : Forces 13 101 11 [1,4,0,0,9,6,7,10,2,0,8,3] [] Required := by
  refine priced 8 [(1,p 0x19314916a40d24418820c2),(2,p 0x1218c6)] ?_
  decide +kernel

theorem step113816 : Forces 13 101 11 [1,4,0,0,9,6,7,0,2,10,8,3] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step61123 : Forces 13 101 10 [1,4,0,0,9,6,7,0,2,0,8,3] [] Required := by
  refine splitGap ?_ step113812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113813⟩, step113814⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113815⟩, True.intro⟩, step113816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61124 : Forces 13 101 10 [1,4,0,0,0,6,7,9,2,0,8,3] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step61125 : Forces 13 101 10 [1,4,0,0,0,6,7,0,2,9,8,3] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step28626 : Forces 13 101 9 [1,4,0,0,0,6,7,0,2,0,8,3] [] Required := by
  refine splitGap ?_ step61120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61121⟩, step61122⟩, step61123⟩, True.intro⟩, True.intro⟩, step61124⟩, True.intro⟩, step61125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13093 : Forces 13 101 8 [1,4,0,0,0,6,7,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step28620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28621⟩, step28622⟩, step28623⟩, True.intro⟩, True.intro⟩, step28624⟩, True.intro⟩, step28625⟩, step28626⟩, True.intro⟩
  decide +kernel

theorem step13094 : Forces 13 101 8 [1,4,0,0,0,6,0,7,2,0,0,3] [] Required := by
  refine priced 10001 [(652,p 0xcb2629231482a49cc4cf34518828c2),(218,p 0xcb2629231482649cc3cd2c418820c2),(217,p 0xcb2629229482649cc34d24418820c2),(652,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step13095 : Forces 13 101 8 [1,4,0,0,0,6,0,0,2,7,0,3] [] Required := by
  refine priced 10002 [(135,p 0xc98b50c5a4caa51cc4cf34618830c2),(61,p 0xc98b50c5a4aaa49cc3cd2c418820c2),(649,p 0xc98b50c5a4aa641cc3cd2c418820c2),(49,p 0xc98b50c5a4aa639cc3cd2c418820c2),(61,p 0xc98b50c5a4aa639cc3cd24418820c2),(587,p 0xc98b50c5a4aa639cc3cd24318818c2),(61,p 0xc98b50c5a4aa639cc3cb24318818c2),(37,p 0x64b5a899e39cc3491c318818c2)] ?_
  decide +kernel

theorem step28627 : Forces 13 101 9 [1,4,0,0,0,6,0,0,2,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step61126 : Forces 13 101 10 [1,4,8,0,0,6,0,0,2,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step61127 : Forces 13 101 10 [1,4,8,9,0,6,0,0,2,0,7,3] [] Required := by
  refine priced 9999 [(667,p 0x1931492e992730f18a40c51852882942),(666,p 0x64c524aa649cc3c62902946)] ?_
  decide +kernel

theorem step181636 : Forces 13 101 12 [1,4,8,0,9,6,0,0,2,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step181637 : Forces 13 101 12 [1,4,8,11,9,6,0,0,2,0,7,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step408734 : Forces 13 101 15 [1,4,8,0,9,6,11,0,2,0,7,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step408735 : Forces 13 101 15 [1,4,8,14,9,6,11,0,2,0,7,3] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step408736 : Forces 13 101 15 [1,4,8,0,9,6,11,14,2,0,7,3] [] Required := by
  refine priced 16 [(1,p 0x19314918a40a51c78c41862083102),(3,p 0x54a5242108)] ?_
  decide +kernel

theorem step408737 : Forces 13 101 15 [1,4,8,0,9,6,11,0,2,14,7,3] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step358590 : Forces 13 101 14 [1,4,8,0,9,6,11,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step408734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408735⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408736⟩, True.intro⟩, step408737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269483 : Forces 13 101 13 [1,4,8,0,9,6,11,0,2,0,7,3] [] Required := by
  refine advance 0 3 ?_ step358590
  decide +kernel

theorem step181638 : Forces 13 101 12 [1,4,8,0,9,6,11,0,2,0,7,3] [] Required := by
  refine advance 1 3 ?_ step269483
  decide +kernel

theorem step181639 : Forces 13 101 12 [1,4,8,0,9,6,0,11,2,0,7,3] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step181640 : Forces 13 101 12 [1,4,8,0,9,6,0,0,2,11,7,3] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step113817 : Forces 13 101 11 [1,4,8,0,9,6,0,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step181636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181637⟩, True.intro⟩, True.intro⟩, step181638⟩, step181639⟩, True.intro⟩, step181640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61128 : Forces 13 101 10 [1,4,8,0,9,6,0,0,2,0,7,3] [] Required := by
  refine advance 10 12 ?_ step113817
  decide +kernel

theorem step181641 : Forces 13 101 12 [1,4,8,0,0,6,9,0,2,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step181642 : Forces 13 101 12 [1,4,8,11,0,6,9,0,2,0,7,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step408738 : Forces 13 101 15 [1,4,8,0,11,6,9,0,2,0,7,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step408739 : Forces 13 101 15 [1,4,8,14,11,6,9,0,2,0,7,3] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step408740 : Forces 13 101 15 [1,4,8,0,11,6,9,14,2,0,7,3] [] Required := by
  refine priced 2 [(1,p 0x54a5242108),(1,p 0x2108)] ?_
  decide +kernel

theorem step408741 : Forces 13 101 15 [1,4,8,0,11,6,9,0,2,14,7,3] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step358591 : Forces 13 101 14 [1,4,8,0,11,6,9,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step408738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408739⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408740⟩, True.intro⟩, step408741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269484 : Forces 13 101 13 [1,4,8,0,11,6,9,0,2,0,7,3] [] Required := by
  refine advance 0 3 ?_ step358591
  decide +kernel

theorem step181643 : Forces 13 101 12 [1,4,8,0,11,6,9,0,2,0,7,3] [] Required := by
  refine advance 1 3 ?_ step269484
  decide +kernel

theorem step181644 : Forces 13 101 12 [1,4,8,0,0,6,9,11,2,0,7,3] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step181645 : Forces 13 101 12 [1,4,8,0,0,6,9,0,2,11,7,3] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step113818 : Forces 13 101 11 [1,4,8,0,0,6,9,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step181641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181642⟩, step181643⟩, True.intro⟩, True.intro⟩, step181644⟩, True.intro⟩, step181645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61129 : Forces 13 101 10 [1,4,8,0,0,6,9,0,2,0,7,3] [] Required := by
  refine advance 10 12 ?_ step113818
  decide +kernel

theorem step61130 : Forces 13 101 10 [1,4,8,0,0,6,0,9,2,0,7,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a41324e61e68a41842082102),(2,p 0x1ce7162108)] ?_
  decide +kernel

theorem step61131 : Forces 13 101 10 [1,4,8,0,0,6,0,0,2,9,7,3] [] Required := by
  refine priced 3 [(1,p 0x4d11ce61a2908)] ?_
  decide +kernel

theorem step28628 : Forces 13 101 9 [1,4,8,0,0,6,0,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step61126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61127⟩, step61128⟩, True.intro⟩, step61129⟩, step61130⟩, True.intro⟩, step61131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61132 : Forces 13 101 10 [1,4,0,8,0,6,0,0,2,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step61133 : Forces 13 101 10 [1,4,9,8,0,6,0,0,2,0,7,3] [] Required := by
  refine priced 9999 [(667,p 0x1931492e992730f18a40c51852882942),(666,p 0x64c524aa649cc3c62902946)] ?_
  decide +kernel

theorem step181646 : Forces 13 101 12 [1,4,0,8,9,6,0,0,2,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step181647 : Forces 13 101 12 [1,4,11,8,9,6,0,0,2,0,7,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step181648 : Forces 13 101 12 [1,4,0,8,9,6,11,0,2,0,7,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step181649 : Forces 13 101 12 [1,4,0,8,9,6,0,11,2,0,7,3] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c834518828c2),(370,p 0x64c52462904c939839ca2c418820c2)] ?_
  decide +kernel

theorem step181650 : Forces 13 101 12 [1,4,0,8,9,6,0,0,2,11,7,3] [] Required := by
  refine collision 3 6 8 12 23 ?_
  decide +kernel

theorem step113819 : Forces 13 101 11 [1,4,0,8,9,6,0,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step181646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181647⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181648⟩, step181649⟩, True.intro⟩, step181650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61134 : Forces 13 101 10 [1,4,0,8,9,6,0,0,2,0,7,3] [] Required := by
  refine advance 10 12 ?_ step113819
  decide +kernel

theorem step61135 : Forces 13 101 10 [1,4,0,8,0,6,9,0,2,0,7,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step61136 : Forces 13 101 10 [1,4,0,8,0,6,0,9,2,0,7,3] [] Required := by
  refine priced 50 [(1,p 0x19314918a41524e626394834618830c2),(1,p 0x19314918a41524e626394834518828c2),(2,p 0x19314916a41324e61e31482c418820c2),(2,p 0x19314914a41324e61e31482c418820c2)] ?_
  decide +kernel

theorem step61137 : Forces 13 101 10 [1,4,0,8,0,6,0,0,2,9,7,3] [] Required := by
  refine priced 9998 [(256,p 0x65524e61e39482c418820c2),(1282,p 0x5531ce61e314824418820c2),(513,p 0x99e39cc34529018c6),(257,p 0x739c294a)] ?_
  decide +kernel

theorem step28629 : Forces 13 101 9 [1,4,0,8,0,6,0,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step61132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61133⟩, True.intro⟩, step61134⟩, True.intro⟩, step61135⟩, step61136⟩, True.intro⟩, step61137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61138 : Forces 13 101 10 [1,4,0,0,8,6,0,0,2,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step61139 : Forces 13 101 10 [1,4,9,0,8,6,0,0,2,0,7,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step181651 : Forces 13 101 12 [1,4,0,9,8,6,0,0,2,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step181652 : Forces 13 101 12 [1,4,11,9,8,6,0,0,2,0,7,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step181653 : Forces 13 101 12 [1,4,0,9,8,6,11,0,2,0,7,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step181654 : Forces 13 101 12 [1,4,0,9,8,6,0,11,2,0,7,3] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c834518828c2),(370,p 0x64c52462904c939839ca2c418820c2)] ?_
  decide +kernel

theorem step181655 : Forces 13 101 12 [1,4,0,9,8,6,0,0,2,11,7,3] [] Required := by
  refine collision 3 6 8 12 23 ?_
  decide +kernel

theorem step113820 : Forces 13 101 11 [1,4,0,9,8,6,0,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step181651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181652⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181653⟩, step181654⟩, True.intro⟩, step181655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61140 : Forces 13 101 10 [1,4,0,9,8,6,0,0,2,0,7,3] [] Required := by
  refine advance 10 12 ?_ step113820
  decide +kernel

theorem step181656 : Forces 13 101 12 [1,4,0,0,8,6,9,0,2,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step181657 : Forces 13 101 12 [1,4,11,0,8,6,9,0,2,0,7,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step269485 : Forces 13 101 13 [1,4,0,11,8,6,9,0,2,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269486 : Forces 13 101 13 [1,4,12,11,8,6,9,0,2,0,7,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step269487 : Forces 13 101 13 [1,4,0,11,8,6,9,12,2,0,7,3] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step269488 : Forces 13 101 13 [1,4,0,11,8,6,9,0,2,12,7,3] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step181658 : Forces 13 101 12 [1,4,0,11,8,6,9,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step269485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269487⟩, True.intro⟩, step269488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181659 : Forces 13 101 12 [1,4,0,0,8,6,9,11,2,0,7,3] [] Required := by
  refine priced 10002 [(769,p 0x326292314814a38f34518828c2),(193,p 0x19314916a40d24418820c2),(384,p 0xa94a4891c318818c2)] ?_
  decide +kernel

theorem step181660 : Forces 13 101 12 [1,4,0,0,8,6,9,0,2,11,7,3] [] Required := by
  refine collision 4 7 8 12 23 ?_
  decide +kernel

theorem step113821 : Forces 13 101 11 [1,4,0,0,8,6,9,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step181656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181657⟩, step181658⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181659⟩, True.intro⟩, step181660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61141 : Forces 13 101 10 [1,4,0,0,8,6,9,0,2,0,7,3] [] Required := by
  refine advance 10 12 ?_ step113821
  decide +kernel

theorem step61142 : Forces 13 101 10 [1,4,0,0,8,6,0,9,2,0,7,3] [] Required := by
  refine priced 10 [(1,p 0x19314918a41524e612728d34518828c2)] ?_
  decide +kernel

theorem step61143 : Forces 13 101 10 [1,4,0,0,8,6,0,0,2,9,7,3] [] Required := by
  refine priced 3 [(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step28630 : Forces 13 101 9 [1,4,0,0,8,6,0,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step61138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61139⟩, step61140⟩, True.intro⟩, True.intro⟩, step61141⟩, step61142⟩, True.intro⟩, step61143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61144 : Forces 13 101 10 [1,4,0,0,0,6,8,0,2,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step61145 : Forces 13 101 10 [1,4,9,0,0,6,8,0,2,0,7,3] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step61146 : Forces 13 101 10 [1,4,0,9,0,6,8,0,2,0,7,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step181661 : Forces 13 101 12 [1,4,0,0,9,6,8,0,2,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step181662 : Forces 13 101 12 [1,4,11,0,9,6,8,0,2,0,7,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step269489 : Forces 13 101 13 [1,4,0,11,9,6,8,0,2,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269490 : Forces 13 101 13 [1,4,12,11,9,6,8,0,2,0,7,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step269491 : Forces 13 101 13 [1,4,0,11,9,6,8,12,2,0,7,3] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step269492 : Forces 13 101 13 [1,4,0,11,9,6,8,0,2,12,7,3] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step181663 : Forces 13 101 12 [1,4,0,11,9,6,8,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step269489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269490⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269491⟩, True.intro⟩, step269492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181664 : Forces 13 101 12 [1,4,0,0,9,6,8,11,2,0,7,3] [] Required := by
  refine priced 10002 [(769,p 0x326292314814a38f34518828c2),(193,p 0x19314916a40d24418820c2),(384,p 0xa94a4891c318818c2)] ?_
  decide +kernel

theorem step181665 : Forces 13 101 12 [1,4,0,0,9,6,8,0,2,11,7,3] [] Required := by
  refine collision 4 7 8 12 23 ?_
  decide +kernel

theorem step113822 : Forces 13 101 11 [1,4,0,0,9,6,8,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step181661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181662⟩, step181663⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181664⟩, True.intro⟩, step181665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61147 : Forces 13 101 10 [1,4,0,0,9,6,8,0,2,0,7,3] [] Required := by
  refine advance 10 12 ?_ step113822
  decide +kernel

theorem step61148 : Forces 13 101 10 [1,4,0,0,0,6,8,9,2,0,7,3] [] Required := by
  refine priced 9999 [(177,p 0x19314918a40c51c5a8c4d33c618830c2),(354,p 0x64c52452904cd24418820c2),(796,p 0x3262923cd24418820c2),(266,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step61149 : Forces 13 101 10 [1,4,0,0,0,6,8,0,2,9,7,3] [] Required := by
  refine priced 3 [(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step28631 : Forces 13 101 9 [1,4,0,0,0,6,8,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step61144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61145⟩, step61146⟩, step61147⟩, True.intro⟩, True.intro⟩, step61148⟩, True.intro⟩, step61149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28632 : Forces 13 101 9 [1,4,0,0,0,6,0,8,2,0,7,3] [] Required := by
  refine collision 7 9 10 12 10 ?_
  decide +kernel

theorem step28633 : Forces 13 101 9 [1,4,0,0,0,6,0,0,2,8,7,3] [] Required := by
  refine collision 8 10 10 12 10 ?_
  decide +kernel

theorem step13096 : Forces 13 101 8 [1,4,0,0,0,6,0,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step28627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28628⟩, step28629⟩, step28630⟩, True.intro⟩, step28631⟩, step28632⟩, True.intro⟩, step28633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6104 : Forces 13 101 7 [1,4,0,0,0,6,0,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step13089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13090⟩, step13091⟩, step13092⟩, True.intro⟩, step13093⟩, step13094⟩, True.intro⟩, step13095⟩, step13096⟩, True.intro⟩
  decide +kernel

theorem step13097 : Forces 13 101 8 [1,4,0,0,0,0,6,0,2,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x1964c524c92839344f2c518828c2),(1,p 0x1964c52499283913cd24418820c2),(1,p 0x64c528990838f34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
