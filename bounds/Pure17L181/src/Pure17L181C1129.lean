import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step90962 : Forces 17 181 15 [1,3,0,0,0,10,0,0,12,9,0,8,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4cae51cc4cf34618830c2),(4,p 0x8506b109ab50c5a4bae51cc44f34618830c2),(12,p 0x8506b0e9ab50c5a4baa49cc44f34518828c2),(8,p 0x84d6b0c98b50b5a4aa641cc3cb24418820c2),(4,p 0x6b5a64b5a88a239cc3491c318818c2),(2,p 0x6b5a2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step90963 : Forces 17 181 15 [1,3,14,0,0,10,0,0,12,9,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5911ce7162108)] ?_
  decide +kernel

theorem step90964 : Forces 17 181 15 [1,3,0,14,0,10,0,0,12,9,0,8,0,6,5,2] [] Required := by
  refine priced 50 [(1,p 0x42835884d5a862d265528e626394834618830c2),(1,p 0x42835884d5a862d265528e622394834618830c2),(1,p 0x42835864c5a862d255320e61e31482c418820c2),(1,p 0x42835864c5a862d255320e61e314824418820c2),(1,p 0x42835864c5a85ad255320e61e314824418820c2),(7,p 0xb5ac88e738529418c6)] ?_
  decide +kernel

theorem step114876 : Forces 17 181 16 [1,3,0,0,14,10,0,0,12,9,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e612728f34618830c2),(4,p 0x42835884d5a862d25d728e610728f34618830c2),(12,p 0x42835874d5a862d25d524e610728f34518828c2),(8,p 0x426b5864c5a85ad255320e60e728b24418820c2),(4,p 0x1ad6992d6a2288e73091c318818c2),(2,p 0x1ad68b5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step114877 : Forces 17 181 16 [1,3,15,0,14,10,0,0,12,9,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad644739c2108)] ?_
  decide +kernel

theorem step114878 : Forces 17 181 16 [1,3,0,15,14,10,0,0,12,9,0,8,0,6,5,2] [] Required := by
  refine priced 9997 [(484,p 0x2141ac4272d4316932a94730839439c834618830c2),(322,p 0x2141ac3a62d431692ea92730839439c834618830c2),(323,p 0x5ad644739c18c6)] ?_
  decide +kernel

theorem step145781 : Forces 17 181 17 [1,3,0,0,14,10,15,0,12,9,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step145782 : Forces 17 181 17 [1,3,16,0,14,10,15,0,12,9,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step168030 : Forces 17 181 18 [1,3,0,16,14,10,15,0,12,9,0,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step168031 : Forces 17 181 18 [1,3,17,16,14,10,15,0,12,9,0,8,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step176123 : Forces 17 181 19 [1,3,0,16,14,10,15,17,12,9,0,8,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step176124 : Forces 17 181 19 [1,3,18,16,14,10,15,17,12,9,0,8,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step176125 : Forces 17 181 19 [1,3,0,16,14,10,15,17,12,9,18,8,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 39 ?_
  decide +kernel

theorem step176126 : Forces 17 181 19 [1,3,0,16,14,10,15,17,12,9,0,8,18,6,5,2] [] Required := by
  refine collision 7 9 12 15 29 ?_
  decide +kernel

theorem step168032 : Forces 17 181 18 [1,3,0,16,14,10,15,17,12,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step176123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176124⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176125⟩, True.intro⟩, step176126⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168033 : Forces 17 181 18 [1,3,0,16,14,10,15,0,12,9,17,8,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step168034 : Forces 17 181 18 [1,3,0,16,14,10,15,0,12,9,0,8,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step145783 : Forces 17 181 17 [1,3,0,16,14,10,15,0,12,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step168030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168032⟩, True.intro⟩, True.intro⟩, step168033⟩, True.intro⟩, step168034⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168035 : Forces 17 181 18 [1,3,0,0,14,10,15,16,12,9,0,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step168036 : Forces 17 181 18 [1,3,17,0,14,10,15,16,12,9,0,8,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step168037 : Forces 17 181 18 [1,3,0,17,14,10,15,16,12,9,0,8,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 31 ?_
  decide +kernel

theorem step168038 : Forces 17 181 18 [1,3,0,0,14,10,15,16,12,9,17,8,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step168039 : Forces 17 181 18 [1,3,0,0,14,10,15,16,12,9,0,8,17,6,5,2] [] Required := by
  refine collision 7 9 12 15 28 ?_
  decide +kernel

theorem step145784 : Forces 17 181 17 [1,3,0,0,14,10,15,16,12,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step168035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168036⟩, step168037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168038⟩, True.intro⟩, step168039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145785 : Forces 17 181 17 [1,3,0,0,14,10,15,0,12,9,16,8,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step145786 : Forces 17 181 17 [1,3,0,0,14,10,15,0,12,9,0,8,16,6,5,2] [] Required := by
  refine collision 4 6 11 13 24 ?_
  decide +kernel

theorem step114879 : Forces 17 181 16 [1,3,0,0,14,10,15,0,12,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145782⟩, step145783⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145784⟩, True.intro⟩, True.intro⟩, step145785⟩, True.intro⟩, step145786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114880 : Forces 17 181 16 [1,3,0,0,14,10,0,15,12,9,0,8,0,6,5,2] [] Required := by
  refine priced 10000 [(652,p 0x2141ac4272d4316918b41528e612728f34618830c2),(109,p 0x10a0d619316a16b49320e60e728d24418820c2),(326,p 0x2d6b0e73891c318818c2),(543,p 0x1ce71218c6)] ?_
  decide +kernel

theorem step114881 : Forces 17 181 16 [1,3,0,0,14,10,0,0,12,9,15,8,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step114882 : Forces 17 181 16 [1,3,0,0,14,10,0,0,12,9,0,8,15,6,5,2] [] Required := by
  refine collision 8 10 12 14 21 ?_
  decide +kernel

theorem step90965 : Forces 17 181 15 [1,3,0,0,14,10,0,0,12,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114877⟩, step114878⟩, True.intro⟩, True.intro⟩, step114879⟩, step114880⟩, True.intro⟩, True.intro⟩, step114881⟩, True.intro⟩, step114882⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114883 : Forces 17 181 16 [1,3,0,0,0,10,14,0,12,9,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step114884 : Forces 17 181 16 [1,3,15,0,0,10,14,0,12,9,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step114885 : Forces 17 181 16 [1,3,0,15,0,10,14,0,12,9,0,8,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac3262d431692a4a0e21061e314824418820c2),(2,p 0x2d6b10840529418c6)] ?_
  decide +kernel

theorem step145787 : Forces 17 181 17 [1,3,0,0,15,10,14,0,12,9,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step145788 : Forces 17 181 17 [1,3,16,0,15,10,14,0,12,9,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step168040 : Forces 17 181 18 [1,3,0,16,15,10,14,0,12,9,0,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step168041 : Forces 17 181 18 [1,3,17,16,15,10,14,0,12,9,0,8,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step168042 : Forces 17 181 18 [1,3,0,16,15,10,14,17,12,9,0,8,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 31 ?_
  decide +kernel

theorem step168043 : Forces 17 181 18 [1,3,0,16,15,10,14,0,12,9,17,8,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step168044 : Forces 17 181 18 [1,3,0,16,15,10,14,0,12,9,0,8,17,6,5,2] [] Required := by
  refine collision 3 5 11 14 31 ?_
  decide +kernel

theorem step145789 : Forces 17 181 17 [1,3,0,16,15,10,14,0,12,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step168040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168042⟩, True.intro⟩, True.intro⟩, step168043⟩, True.intro⟩, step168044⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168045 : Forces 17 181 18 [1,3,0,0,15,10,14,16,12,9,0,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step168046 : Forces 17 181 18 [1,3,17,0,15,10,14,16,12,9,0,8,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step168047 : Forces 17 181 18 [1,3,0,17,15,10,14,16,12,9,0,8,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 42 ?_
  decide +kernel

theorem step168048 : Forces 17 181 18 [1,3,0,0,15,10,14,16,12,9,17,8,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step168049 : Forces 17 181 18 [1,3,0,0,15,10,14,16,12,9,0,8,17,6,5,2] [] Required := by
  refine collision 6 8 12 16 30 ?_
  decide +kernel

theorem step145790 : Forces 17 181 17 [1,3,0,0,15,10,14,16,12,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step168045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168046⟩, step168047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168048⟩, True.intro⟩, step168049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145791 : Forces 17 181 17 [1,3,0,0,15,10,14,0,12,9,16,8,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step145792 : Forces 17 181 17 [1,3,0,0,15,10,14,0,12,9,0,8,16,6,5,2] [] Required := by
  refine collision 5 7 11 13 24 ?_
  decide +kernel

theorem step114886 : Forces 17 181 16 [1,3,0,0,15,10,14,0,12,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145788⟩, step145789⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145790⟩, True.intro⟩, True.intro⟩, step145791⟩, True.intro⟩, step145792⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114887 : Forces 17 181 16 [1,3,0,0,0,10,14,15,12,9,0,8,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x42835864c5a862d23cd24418820c2),(2,p 0xb5ac59218c6)] ?_
  decide +kernel

theorem step114888 : Forces 17 181 16 [1,3,0,0,0,10,14,0,12,9,15,8,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step114889 : Forces 17 181 16 [1,3,0,0,0,10,14,0,12,9,0,8,15,6,5,2] [] Required := by
  refine collision 8 10 12 14 21 ?_
  decide +kernel

theorem step90966 : Forces 17 181 15 [1,3,0,0,0,10,14,0,12,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114884⟩, step114885⟩, step114886⟩, True.intro⟩, True.intro⟩, step114887⟩, True.intro⟩, True.intro⟩, step114888⟩, True.intro⟩, step114889⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114890 : Forces 17 181 16 [1,3,0,0,0,10,0,14,12,9,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d231682e51cc4cf34618830c2),(4,p 0x42835884d5a862d22d682e51cc44f34618830c2),(12,p 0x42835874d5a862d22d682a49cc44f34518828c2),(8,p 0x2135ac3262d42d692641cc3cb24418820c2),(4,p 0x1ad6992d6a2239cc3491c318818c2),(2,p 0x1ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step114891 : Forces 17 181 16 [1,3,15,0,0,10,0,14,12,9,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad61ce7162108)] ?_
  decide +kernel

theorem step114892 : Forces 17 181 16 [1,3,0,15,0,10,0,14,12,9,0,8,0,6,5,2] [] Required := by
  refine priced 9997 [(476,p 0x2141ac426ad4316918b41528e622394834618830c2),(476,p 0x10a0d619316a16b49320e61e314824418820c2),(1429,p 0x2d6b0e738529418c6)] ?_
  decide +kernel

theorem step145793 : Forces 17 181 17 [1,3,0,0,15,10,0,14,12,9,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e612728f34618830c2),(4,p 0x2141ac426ad4316916b41728e610728f34618830c2),(12,p 0x2141ac3a6ad4316916b41524e610728f34518828c2),(8,p 0x109ad619316a16b49320e60e728b24418820c2),(4,p 0x6b5a64b5a888e73091c318818c2),(2,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step145794 : Forces 17 181 17 [1,3,16,0,15,10,0,14,12,9,0,8,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x8506b0c98b50c5a4990730739468841842082102),(2,p 0x16b58739c2108)] ?_
  decide +kernel

theorem step145795 : Forces 17 181 17 [1,3,0,16,15,10,0,14,12,9,0,8,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x10a0d621356a18b48c5a0a94730839439c834618830c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step145796 : Forces 17 181 17 [1,3,0,0,15,10,16,14,12,9,0,8,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 26 ?_
  decide +kernel

theorem step145797 : Forces 17 181 17 [1,3,0,0,15,10,0,14,12,9,16,8,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step145798 : Forces 17 181 17 [1,3,0,0,15,10,0,14,12,9,0,8,16,6,5,2] [] Required := by
  refine collision 7 10 11 15 35 ?_
  decide +kernel

theorem step114893 : Forces 17 181 16 [1,3,0,0,15,10,0,14,12,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145794⟩, step145795⟩, True.intro⟩, True.intro⟩, step145796⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145797⟩, True.intro⟩, step145798⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114894 : Forces 17 181 16 [1,3,0,0,0,10,15,14,12,9,0,8,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x42835864c5a862d23cd24418820c2),(2,p 0xb5ac59218c6)] ?_
  decide +kernel

theorem step114895 : Forces 17 181 16 [1,3,0,0,0,10,0,14,12,9,15,8,0,6,5,2] [] Required := by
  refine priced 9998 [(182,p 0x8506b0835639aa2e51cc4cf34618830c2),(363,p 0x8506b0835639aa2e51cc44f34618830c2),(182,p 0x8506b0835635aa2e51cc44f34618830c2),(364,p 0x39ce2c91c318818c2),(182,p 0x1ce71218c6)] ?_
  decide +kernel

theorem step114896 : Forces 17 181 16 [1,3,0,0,0,10,0,14,12,9,0,8,15,6,5,2] [] Required := by
  refine collision 7 9 12 15 26 ?_
  decide +kernel

theorem step90967 : Forces 17 181 15 [1,3,0,0,0,10,0,14,12,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114891⟩, step114892⟩, step114893⟩, True.intro⟩, step114894⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114895⟩, True.intro⟩, step114896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90968 : Forces 17 181 15 [1,3,0,0,0,10,0,0,12,9,14,8,0,6,5,2] [] Required := by
  refine priced 10004 [(444,p 0x42835841ab1ed50d6a4cae51cc4cf34618830c2),(223,p 0x2141ac20d58d6a8cae51cc4cf34618830c2),(666,p 0x2239ce2c91c318818c2),(667,p 0x739c2108)] ?_
  decide +kernel

theorem step90969 : Forces 17 181 15 [1,3,0,0,0,10,0,0,12,9,0,8,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab50c5a4cae51cc4cf34618830c2),(4,p 0x109ab50c5a4bae51cc44f34618830c2),(12,p 0xe9ab50c5a4baa49cc44f34518828c2),(8,p 0xc98b50b5a4aa641cc3cb24418820c2),(4,p 0x64b5a88a239cc3491c318818c2),(2,p 0x2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step71749 : Forces 17 181 14 [1,3,0,0,0,10,0,0,12,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step90962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90963⟩, step90964⟩, step90965⟩, True.intro⟩, step90966⟩, step90967⟩, True.intro⟩, True.intro⟩, step90968⟩, True.intro⟩, step90969⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53852 : Forces 17 181 13 [1,3,0,0,0,10,0,0,12,9,0,8,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71749
  decide +kernel

theorem step53853 : Forces 17 181 13 [1,3,0,0,0,10,0,0,0,9,12,8,0,6,5,2] [] Required := by
  refine priced 10005 [(667,p 0x8506b083563daa32cae51cc45134618830c2),(666,p 0x2a89e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step53854 : Forces 17 181 13 [1,3,0,0,0,10,0,0,0,9,0,8,12,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a32cae51cc4cf34618830c2),(4,p 0x21356a32bae51cc44f34618830c2),(12,p 0x1d356a32baa49cc44f34518828c2),(8,p 0x19316a2eaa641cc3cb24418820c2),(4,p 0x192d6a2a8a239cc3491c318818c2),(2,p 0xb5ac9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step53855 : Forces 17 181 13 [1,3,0,0,0,0,10,0,0,9,0,8,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10a0d621356a32c9683954cf34618830c2),(4,p 0x10a0d621356a32b96839544f34618830c2),(12,p 0x10a0d61d356a32b94839344f34518828c2),(8,p 0x109ad619316a2ea9283913cb24418820c2),(4,p 0x1ad6992d6a2a890838f3491c318818c2),(2,p 0x1ad68b5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step53856 : Forces 17 181 13 [1,3,12,0,0,0,10,0,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84206962108)] ?_
  decide +kernel

theorem step90970 : Forces 17 181 15 [1,3,0,12,0,0,10,0,0,9,0,8,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41caa6394834618830c2),(4,p 0x8506b109ab5195cb41caa2394834618830c2),(12,p 0x8506b0e9ab5195ca41c9a2394834518828c2),(8,p 0x84d6b0c98b51754941c89e294824418820c2),(4,p 0x35ad325ad455121071e314a1c318818c2),(2,p 0x35ad16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step90971 : Forces 17 181 15 [1,3,14,12,0,0,10,0,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b59321081a294a)] ?_
  decide +kernel

theorem step90972 : Forces 17 181 15 [1,3,0,12,14,0,10,0,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 33 [(3,p 0x42835874d5a8cae520e4c8314398834518828c2),(1,p 0x5ad64c8420318c1c318818c2),(2,p 0x5ad64c8420318c)] ?_
  decide +kernel

theorem step114897 : Forces 17 181 16 [1,3,0,12,0,14,10,0,0,9,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step114898 : Forces 17 181 16 [1,3,15,12,0,14,10,0,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c8420294a)] ?_
  decide +kernel

theorem step114899 : Forces 17 181 16 [1,3,0,12,15,14,10,0,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x10a0d61d356a32b948389418420a34518828c2),(1,p 0x5ad64c842018c6)] ?_
  decide +kernel

theorem step145799 : Forces 17 181 17 [1,3,0,12,0,14,10,15,0,9,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step145800 : Forces 17 181 17 [1,3,16,12,0,14,10,15,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 10002 [(714,p 0x10a0d619316a2e525025271e3148),(715,p 0x84e6b0c98b51525281a2948),(3571,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step145801 : Forces 17 181 17 [1,3,0,12,16,14,10,15,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step145802 : Forces 17 181 17 [1,3,0,12,0,14,10,15,16,9,0,8,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step145803 : Forces 17 181 17 [1,3,0,12,0,14,10,15,0,9,16,8,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step145804 : Forces 17 181 17 [1,3,0,12,0,14,10,15,0,9,0,8,16,6,5,2] [] Required := by
  refine collision 5 7 11 13 24 ?_
  decide +kernel

theorem step114900 : Forces 17 181 16 [1,3,0,12,0,14,10,15,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145800⟩, True.intro⟩, step145801⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145802⟩, True.intro⟩, step145803⟩, True.intro⟩, step145804⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114901 : Forces 17 181 16 [1,3,0,12,0,14,10,0,15,9,0,8,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step114902 : Forces 17 181 16 [1,3,0,12,0,14,10,0,0,9,15,8,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step114903 : Forces 17 181 16 [1,3,0,12,0,14,10,0,0,9,0,8,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step90973 : Forces 17 181 15 [1,3,0,12,0,14,10,0,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114898⟩, True.intro⟩, step114899⟩, True.intro⟩, True.intro⟩, step114900⟩, step114901⟩, True.intro⟩, step114902⟩, True.intro⟩, step114903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90974 : Forces 17 181 15 [1,3,0,12,0,0,10,14,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 9997 [(476,p 0x4283587cd5a8c96940a49c9a239482c518828c2),(476,p 0x4283586cc5a8c94940a49c89e31482c518828c2),(1429,p 0xb5ac4a5234529418c6)] ?_
  decide +kernel

theorem step90975 : Forces 17 181 15 [1,3,0,12,0,0,10,0,14,9,0,8,0,6,5,2] [] Required := by
  refine priced 20 [(1,p 0x42835874d5a862d25ca41c99e39482c518828c2),(1,p 0x4283586cc5a862d25ca41c99e39482c518828c2),(2,p 0xb5ac421034529418c6)] ?_
  decide +kernel

theorem step90976 : Forces 17 181 15 [1,3,0,12,0,0,10,0,0,9,14,8,0,6,5,2] [] Required := by
  refine priced 10005 [(435,p 0x42835841ab1ad5195ca41c9a239482c518828c2),(435,p 0x2141ac1cd59954a41c89e31482c518828c2),(2173,p 0x26421034529418c6),(435,p 0x8420318c)] ?_
  decide +kernel

theorem step90977 : Forces 17 181 15 [1,3,0,12,0,0,10,0,0,9,0,8,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41caa6394834618830c2),(4,p 0x109ab5195cb41caa2394834618830c2),(12,p 0xe9ab5195ca41c9a2394834518828c2),(8,p 0xc98b51754941c89e294824418820c2),(4,p 0x325ad455121071e314a1c318818c2),(2,p 0x16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step71750 : Forces 17 181 14 [1,3,0,12,0,0,10,0,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step90970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90971⟩, True.intro⟩, step90972⟩, step90973⟩, True.intro⟩, step90974⟩, step90975⟩, True.intro⟩, step90976⟩, True.intro⟩, step90977⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53857 : Forces 17 181 13 [1,3,0,12,0,0,10,0,0,9,0,8,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71750
  decide +kernel

theorem step90978 : Forces 17 181 15 [1,3,0,0,12,0,10,0,0,9,0,8,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41ca92628f34618830c2),(4,p 0x8506b109ab5195cb41ca90628f34618830c2),(12,p 0x8506b0e9ab5195ca41c990628f34518828c2),(8,p 0x84d6b0c98b51754941c88e628b24418820c2),(4,p 0xd6b4c96b51544841c78c62891c318818c2),(2,p 0x35ad16b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step90979 : Forces 17 181 15 [1,3,14,0,12,0,10,0,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac99084063182108)] ?_
  decide +kernel

theorem step90980 : Forces 17 181 15 [1,3,0,14,12,0,10,0,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 33 [(3,p 0x42835874d5a8cae520e4c8314398834518828c2),(1,p 0x5ad64c8420318c1c318818c2),(2,p 0x5ad64c8420318c)] ?_
  decide +kernel

theorem step114904 : Forces 17 181 16 [1,3,0,0,12,14,10,0,0,9,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290612828f34618830c2),(4,p 0x42835884d5a8cae5a0e290610828f34618830c2),(12,p 0x42835874d5a8cae520e250610828f34518828c2),(8,p 0x2135ac3262d45d5250710830b24418820c2),(4,p 0x1ad6992d6a2a89083891c318818c2),(2,p 0x1ad68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step114905 : Forces 17 181 16 [1,3,15,0,12,14,10,0,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84202108)] ?_
  decide +kernel

theorem step114906 : Forces 17 181 16 [1,3,0,15,12,14,10,0,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x10a0d61d356a32b948389418420a34518828c2),(1,p 0x5ad64c842018c6)] ?_
  decide +kernel

theorem step145805 : Forces 17 181 17 [1,3,0,0,12,14,10,15,0,9,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step168050 : Forces 17 181 18 [1,3,16,0,12,14,10,15,0,9,0,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step168051 : Forces 17 181 18 [1,3,16,17,12,14,10,15,0,9,0,8,0,6,5,2] [] Required := by
  refine collision 1 4 4 7 36 ?_
  decide +kernel

theorem step168052 : Forces 17 181 18 [1,3,16,0,12,14,10,15,17,9,0,8,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step168053 : Forces 17 181 18 [1,3,16,0,12,14,10,15,0,9,17,8,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step168054 : Forces 17 181 18 [1,3,16,0,12,14,10,15,0,9,0,8,17,6,5,2] [] Required := by
  refine collision 4 7 11 15 36 ?_
  decide +kernel

theorem step145806 : Forces 17 181 17 [1,3,16,0,12,14,10,15,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step168050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168052⟩, True.intro⟩, step168053⟩, True.intro⟩, step168054⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145807 : Forces 17 181 17 [1,3,0,16,12,14,10,15,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 9997 [(339,p 0x8506b10a0b519312816938a4984a4a3c718838c2),(508,p 0x4283586cc5a8c94940a49c4a4c2c518828c2),(339,p 0x16b5894a418c6),(339,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step145808 : Forces 17 181 17 [1,3,0,0,12,14,10,15,16,9,0,8,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step145809 : Forces 17 181 17 [1,3,0,0,12,14,10,15,0,9,16,8,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step145810 : Forces 17 181 17 [1,3,0,0,12,14,10,15,0,9,0,8,16,6,5,2] [] Required := by
  refine collision 5 7 11 13 24 ?_
  decide +kernel

theorem step114907 : Forces 17 181 16 [1,3,0,0,12,14,10,15,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145806⟩, step145807⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145808⟩, True.intro⟩, step145809⟩, True.intro⟩, step145810⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114908 : Forces 17 181 16 [1,3,0,0,12,14,10,0,15,9,0,8,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step114909 : Forces 17 181 16 [1,3,0,0,12,14,10,0,0,9,15,8,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step114910 : Forces 17 181 16 [1,3,0,0,12,14,10,0,0,9,0,8,15,6,5,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step90981 : Forces 17 181 15 [1,3,0,0,12,14,10,0,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114905⟩, step114906⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114907⟩, step114908⟩, True.intro⟩, step114909⟩, True.intro⟩, step114910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114911 : Forces 17 181 16 [1,3,0,0,12,0,10,14,0,9,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step114912 : Forces 17 181 16 [1,3,15,0,12,0,10,14,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step114913 : Forces 17 181 16 [1,3,0,15,12,0,10,14,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 10000 [(556,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(555,p 0x2141ac3662d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step145811 : Forces 17 181 17 [1,3,0,0,12,15,10,14,0,9,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step145812 : Forces 17 181 17 [1,3,16,0,12,15,10,14,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x8506b109ab5192d2814938949878a41852082902),(2,p 0x8506b0e98b519292814938949868a41852082902),(5,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step145813 : Forces 17 181 17 [1,3,0,16,12,15,10,14,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 9997 [(339,p 0x8506b10a0b519312816938a4984a4a3c718838c2),(508,p 0x4283586cc5a8c94940a49c4a4c2c518828c2),(339,p 0x16b5894a418c6),(339,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step145814 : Forces 17 181 17 [1,3,0,0,12,15,10,14,16,9,0,8,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step145815 : Forces 17 181 17 [1,3,0,0,12,15,10,14,0,9,16,8,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step145816 : Forces 17 181 17 [1,3,0,0,12,15,10,14,0,9,0,8,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step114914 : Forces 17 181 16 [1,3,0,0,12,15,10,14,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145812⟩, step145813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145814⟩, True.intro⟩, step145815⟩, True.intro⟩, step145816⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114915 : Forces 17 181 16 [1,3,0,0,12,0,10,14,15,9,0,8,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step114916 : Forces 17 181 16 [1,3,0,0,12,0,10,14,0,9,15,8,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step114917 : Forces 17 181 16 [1,3,0,0,12,0,10,14,0,9,0,8,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49ca92628f34618830c2),(4,p 0x84d5a8c96940b49ca90628f34618830c2),(12,p 0x74d5a8c96940a49c990628f34518828c2),(8,p 0x64c5a8b94940949c88e628b24418820c2),(4,p 0xc96b50a4a478c62891c318818c2),(2,p 0x5ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step90982 : Forces 17 181 15 [1,3,0,0,12,0,10,14,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114912⟩, step114913⟩, True.intro⟩, step114914⟩, True.intro⟩, True.intro⟩, step114915⟩, True.intro⟩, step114916⟩, True.intro⟩, step114917⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114918 : Forces 17 181 16 [1,3,0,0,12,0,10,0,14,9,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41ca92628f34618830c2),(4,p 0x42835884d5a862d25cb41ca90628f34618830c2),(12,p 0x42835874d5a862d25ca41c990628f34518828c2),(8,p 0x426b5864c5a85ad254941c88e628b24418820c2),(4,p 0x35ad325ad444841c78c62891c318818c2),(2,p 0xd6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step114919 : Forces 17 181 16 [1,3,15,0,12,0,10,0,14,9,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step114920 : Forces 17 181 16 [1,3,0,15,12,0,10,0,14,9,0,8,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2141ac3662d431692e520e4c831439882c518828c2),(370,p 0x2141ac3662d431692a520e44731431882c518828c2),(1111,p 0xb5ac318c)] ?_
  decide +kernel

theorem step145817 : Forces 17 181 17 [1,3,0,0,12,15,10,0,14,9,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step145818 : Forces 17 181 17 [1,3,16,0,12,15,10,0,14,9,0,8,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x10a0d621356a18b497290712830841478a41852082902),(2,p 0x10a0d61d316a18b495290712830841468a41852082902),(5,p 0x16b5884202108)] ?_
  decide +kernel

theorem step145819 : Forces 17 181 17 [1,3,0,16,12,15,10,0,14,9,0,8,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x8506b0e98b50c5a4a948389418420a2c518828c2),(1,p 0x16b58842018c6)] ?_
  decide +kernel

theorem step145820 : Forces 17 181 17 [1,3,0,0,12,15,10,16,14,9,0,8,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x2141ac3a62d4316916b40f2c518828c2),(1,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step145821 : Forces 17 181 17 [1,3,0,0,12,15,10,0,14,9,16,8,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step145822 : Forces 17 181 17 [1,3,0,0,12,15,10,0,14,9,0,8,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step114921 : Forces 17 181 16 [1,3,0,0,12,15,10,0,14,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145818⟩, step145819⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145820⟩, True.intro⟩, True.intro⟩, step145821⟩, True.intro⟩, step145822⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114922 : Forces 17 181 16 [1,3,0,0,12,0,10,15,14,9,0,8,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x10a0d61d316a18b48b5a0990628d2c518828c2),(1,p 0x5ad618c61218c6)] ?_
  decide +kernel

theorem step114923 : Forces 17 181 16 [1,3,0,0,12,0,10,0,14,9,15,8,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step114924 : Forces 17 181 16 [1,3,0,0,12,0,10,0,14,9,0,8,15,6,5,2] [] Required := by
  refine collision 8 10 11 13 23 ?_
  decide +kernel

theorem step90983 : Forces 17 181 15 [1,3,0,0,12,0,10,0,14,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114919⟩, step114920⟩, True.intro⟩, step114921⟩, True.intro⟩, step114922⟩, True.intro⟩, True.intro⟩, step114923⟩, True.intro⟩, step114924⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90984 : Forces 17 181 15 [1,3,0,0,12,0,10,0,0,9,14,8,0,6,5,2] [] Required := by
  refine priced 10003 [(333,p 0x42835841ab20d51b64c41ca9262913c718838c2),(334,p 0x42835841ab1ad5195cb41c990628f2c518828c2),(500,p 0x1321080c63091c318818c2),(500,p 0x26421018c61218c6)] ?_
  decide +kernel

theorem step90985 : Forces 17 181 15 [1,3,0,0,12,0,10,0,0,9,0,8,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41ca92628f34618830c2),(4,p 0x109ab5195cb41ca90628f34618830c2),(12,p 0xe9ab5195ca41c990628f34518828c2),(8,p 0xc98b51754941c88e628b24418820c2),(4,p 0xc96b51544841c78c62891c318818c2),(2,p 0x16b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step71751 : Forces 17 181 14 [1,3,0,0,12,0,10,0,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step90978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90979⟩, step90980⟩, True.intro⟩, step90981⟩, True.intro⟩, step90982⟩, step90983⟩, True.intro⟩, step90984⟩, True.intro⟩, step90985⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53858 : Forces 17 181 13 [1,3,0,0,12,0,10,0,0,9,0,8,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71751
  decide +kernel

end Pure17L181
